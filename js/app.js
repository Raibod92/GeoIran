/* =========================================================================
   GeoIran – Application Engine  v2
   طراح و برنامه‌نویس: رایبد وظیفه‌شناس (Raybod)
   موتور نقشه، لایه‌ها، نقشه پایه، جست‌وجو، مقایسه، داشبورد آماری،
   نمودار، آزمون (چندگزینه‌ای و مکان‌یابی)، مأموریت، نشانک، صوتی، چاپ و اشتراک
   ========================================================================= */
'use strict';

/* --------------------------------- ابزار -------------------------------- */
const $  = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => Array.from(r.querySelectorAll(s));
const fa = n => (n === null || n === undefined) ? '—' : Number(n).toLocaleString('fa-IR');
const faDec = (n, d = 1) => (n === null || n === undefined) ? '—' : Number(n).toLocaleString('fa-IR', { minimumFractionDigits: d, maximumFractionDigits: d });
const NA = '<span class="v na">داده موجود نیست</span>';

function toast(msg, ms = 2600) {
  const t = $('#toast');
  t.textContent = msg;
  t.classList.add('show');
  clearTimeout(t._t);
  t._t = setTimeout(() => t.classList.remove('show'), ms);
}
function openSheet(id) { const s = $('#' + id); if (s) s.classList.add('open'); }
function closeSheet(id) { const s = $('#' + id); if (s) s.classList.remove('open'); }
function debounce(fn, ms) { let t; return (...a) => { clearTimeout(t); t = setTimeout(() => fn(...a), ms); }; }
function shuffle(a) { const r = a.slice(); for (let i = r.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [r[i], r[j]] = [r[j], r[i]]; } return r; }

/* ------------------------- تولید نرمال ماهانه اقلیم ---------------------- */
/* از میانگین سالانه واقعی + دامنه فصلی + الگوی بارش، منحنی ماهانه ساخته می‌شود.
   این منحنی «مدل‌سازی‌شده» است و در نمودار با همان برچسب نمایش داده می‌شود. */
function monthlyClimate(p) {
  const t = [], pr = [];
  for (let m = 0; m < 12; m++) {
    const season = Math.cos(2 * Math.PI * (m - 6) / 12);
    t.push(+(p.t + p.amp * season).toFixed(1));
  }
  const w = PRECIP_REGIMES[p.regime] || PRECIP_REGIMES.continental;
  const sum = w.reduce((a, b) => a + b, 0);
  for (let m = 0; m < 12; m++) pr.push(+(p.p * w[m] / sum).toFixed(1));
  return { temp: t, precip: pr };
}

/* ------------------------------ پوسته رنگ ------------------------------- */
function lerp(a, b, t) { return a + (b - a) * t; }
function rampColor(r, stops) {
  r = Math.max(0, Math.min(1, r));
  const seg = Math.min(stops.length - 1, Math.floor(r * (stops.length - 1)));
  const lt = r * (stops.length - 1) - seg;
  const a = stops[seg], b = stops[Math.min(seg + 1, stops.length - 1)];
  return `rgb(${Math.round(lerp(a[0], b[0], lt))},${Math.round(lerp(a[1], b[1], lt))},${Math.round(lerp(a[2], b[2], lt))})`;
}
const STOPS = {
  temp:   [[47, 120, 214], [47, 185, 214], [53, 193, 125], [242, 181, 68], [229, 90, 74]],
  precip: [[150, 104, 66], [214, 168, 74], [173, 201, 88], [73, 176, 150], [47, 130, 200], [35, 70, 160]],
  elev:   [[60, 116, 78], [110, 160, 90], [200, 182, 120], [166, 126, 84], [120, 92, 70], [240, 240, 246]]
};
function tempColor(t, min, max)   { return rampColor((t - min) / (max - min || 1), STOPS.temp); }
function precipColor(p, min, max) { return rampColor((p - min) / (max - min || 1), STOPS.precip); }
function elevColor(e, min, max)   { return rampColor((e - min) / (max - min || 1), STOPS.elev); }
function cssStops(mode) {
  return STOPS[mode].map(c => `rgb(${c[0]},${c[1]},${c[2]})`);
}

/* ------------------------------- وضعیت -------------------------------- */
const State = {
  theme: localStorage.getItem('geoiran-theme') || 'dark',
  basemap: localStorage.getItem('geoiran-basemap') || 'dark',
  voice: localStorage.getItem('geoiran-voice') === '1',
  activeLayers: { provinces: true, capitals: true, habitats: true, protected: false, features: true, rivers: true, peaks: false, climate: false },
  climateMode: 'temp',
  selected: null,
  measure: false,
  coord: false,
  compare: { a: null, b: null, mode: 'province' },
  bookmarks: JSON.parse(localStorage.getItem('geoiran-bookmarks') || '[]'),
  progress: JSON.parse(localStorage.getItem('geoiran-progress') || '{"missions":{},"quizBest":0,"quizTotal":0,"discovered":{"habitat":[],"feature":[],"protected":[],"compare":0}}'),
  currentInfo: null,
  quiz: { mode: 'choice', mapActive: false, task: null, order: [], i: 0, score: 0, answered: false }
};
function saveProgress() { localStorage.setItem('geoiran-progress', JSON.stringify(State.progress)); }
function saveBookmarks() { localStorage.setItem('geoiran-bookmarks', JSON.stringify(State.bookmarks)); }

/* --------------------------------- نقشه -------------------------------- */
let map, provincesLayer, capitalsLayer, habitatsLayer, protectedLayer, featuresLayer, riversLayer, peaksLayer,
    measureLayer, labelsLayer, baseTile, locateMarker, locateCircle;
const provinceIndex = {};   // en -> leaflet layer
const provinceCenter = {};  // en -> {lat,lng}

/* نقشه‌های پایه */
/* -------------------------------------------------------------------------
   Basemap engine
   اگر کلید رایگان MapTiler تنظیم شده باشد، سبک‌های باکیفیت MapTiler استفاده
   می‌شوند؛ در غیر این‌صورت نقشه‌های رایگان بدون کلید به‌کار می‌روند.
   نکته امنیتی: کلید را در پنل MapTiler محدود به دامنه (Allowed Origins) کنید.
   ------------------------------------------------------------------------- */
const MAPTILER_KEY = 'JLgciLz6rjDeljhjUdMV';
const MT_ATTR = '&copy; MapTiler &copy; OpenStreetMap';
const mtUrl = s => 'https://api.maptiler.com/maps/' + s + '/256/{z}/{x}/{y}.png?key=' + MAPTILER_KEY;

const BASEMAPS_MT = [
  { id: 'dark',      name: 'تیره',     emoji: '🌙', url: mtUrl('streets-v4-dark'), attr: MT_ATTR },
  { id: 'light',     name: 'روشن',     emoji: '☀️', url: mtUrl('streets-v4'),      attr: MT_ATTR },
  { id: 'voyager',   name: 'رنگی',     emoji: '🎨', url: mtUrl('bright-v2'),       attr: MT_ATTR },
  { id: 'terrain',   name: 'ناهمواری', emoji: '⛰️', url: mtUrl('outdoor-v4'),      attr: MT_ATTR },
  { id: 'satellite', name: 'ماهواره',  emoji: '🛰️', url: mtUrl('hybrid'),          attr: MT_ATTR },
  { id: 'ocean',     name: 'دریاها',   emoji: '🌊', url: mtUrl('ocean'),           attr: MT_ATTR },
  { id: 'streets',   name: 'خیابانی',  emoji: '🛣️', url: mtUrl('openstreetmap'),   attr: MT_ATTR }
];

const BASEMAPS_FREE = [
  { id: 'dark',      name: 'تیره',     emoji: '🌙', url: 'https://{s}.basemaps.cartocdn.com/dark_all/{z}/{x}/{y}{r}.png',              attr: '&copy; OpenStreetMap &copy; CARTO' },
  { id: 'light',     name: 'روشن',     emoji: '☀️', url: 'https://{s}.basemaps.cartocdn.com/light_all/{z}/{x}/{y}{r}.png',             attr: '&copy; OpenStreetMap &copy; CARTO' },
  { id: 'voyager',   name: 'رنگی',     emoji: '🎨', url: 'https://{s}.basemaps.cartocdn.com/rastertiles/voyager/{z}/{x}/{y}{r}.png',    attr: '&copy; OpenStreetMap &copy; CARTO' },
  { id: 'terrain',   name: 'ناهمواری', emoji: '⛰️', url: 'https://{s}.tile.opentopomap.org/{z}/{x}/{y}.png',                          attr: '&copy; OpenStreetMap &copy; OpenTopoMap (CC-BY-SA)' },
  { id: 'satellite', name: 'ماهواره',  emoji: '🛰️', url: 'https://tiles.maps.eox.at/wmts/1.0.0/s2cloudless-2020_3857/default/g/{z}/{y}/{x}.jpg', attr: 'Sentinel-2 cloudless &copy; EOX (CC-BY-SA)' },
  { id: 'hot',       name: 'انساندوست', emoji: '🌐', url: 'https://{s}.tile.openstreetmap.fr/hot/{z}/{x}/{y}.png',                    attr: '&copy; OpenStreetMap &copy; HOT' },
  { id: 'streets',   name: 'خیابانی',  emoji: '🛣️', url: 'https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png',                        attr: '&copy; OpenStreetMap' }
];
const BASEMAPS = MAPTILER_KEY ? BASEMAPS_MT : BASEMAPS_FREE;
function basemapById(id) { return BASEMAPS.find(b => b.id === id) || BASEMAPS[0]; }

function initMap() {
  map = L.map('map', { zoomControl: false, minZoom: 4, maxZoom: 12, attributionControl: true })
         .setView([32.4, 53.7], 5);
  setBasemap(State.basemap, true);

  map.createPane('labelsPane');
  map.getPane('labelsPane').style.zIndex = 650;
  map.getPane('labelsPane').style.pointerEvents = 'none';

  loadProvinces();
  buildMarkerLayers();

  map.on('mousemove', e => {
    if (State.coord) $('#stCoord').textContent = `${faDec(e.latlng.lat, 3)}° N , ${faDec(e.latlng.lng, 3)}° E`;
  });
  map.on('click', onMapClick);
}

function setBasemap(id, silent) {
  const bm = basemapById(id);
  State.basemap = bm.id;
  localStorage.setItem('geoiran-basemap', bm.id);
  if (baseTile) map.removeLayer(baseTile);
  baseTile = L.tileLayer(bm.url, { maxZoom: 19, attribution: bm.attr + ' | مرزها: geoBoundaries | GeoIran — رایبد وظیفه‌شناس' }).addTo(map);
  if (baseTile.bringToBack) baseTile.bringToBack();
  const st = $('#stBasemap'); if (st) st.textContent = bm.name;
  $$('.bm-opt').forEach(el => el.classList.toggle('on', el.dataset.bm === bm.id));
  if (!silent) toast(`نقشه پایه: ${bm.name}`);
}

function renderBasemapPanel() {
  $('#basemapGrid').innerHTML = BASEMAPS.map(b => `
    <div class="bm-opt ${State.basemap === b.id ? 'on' : ''}" data-bm="${b.id}">
      <div class="thumb" style="background:${thumbBg(b.id)}">${b.emoji}</div>
      <div class="cap">${b.name}</div>
    </div>`).join('');
  $$('.bm-opt').forEach(el => el.onclick = () => setBasemap(el.dataset.bm));
}
function thumbBg(id) {
  switch (id) {
    case 'dark': return 'linear-gradient(135deg,#0b1730,#132a4e)';
    case 'light': return 'linear-gradient(135deg,#dbe8f8,#f2f7ff)';
    case 'satellite': return 'linear-gradient(135deg,#2b4a2b,#5a7d4a)';
    case 'terrain': return 'linear-gradient(135deg,#c9d6a8,#8fa87a)';
    case 'ocean': return 'linear-gradient(135deg,#1b4a6b,#2f7ba8)';
    case 'hot': return 'linear-gradient(135deg,#e8d9c0,#c9b48f)';
    case 'streets': return 'linear-gradient(135deg,#e3ddcf,#b9c9a8)';
    default: return 'linear-gradient(135deg,#9fc7e8,#cfdff2)';
  }
}

/* --------------------------- لایه استان‌ها ------------------------------ */
async function loadProvinces() {
  const ml = $('#mapLoading'); if (ml) ml.classList.add('show');
  try {
    const res = await fetch('data/iran-provinces.geojson');
    const geo = await res.json();
    provincesLayer = L.geoJSON(geo, {
      style: provStyle,
      onEachFeature: (f, layer) => {
        const en = f.properties.shapeName;
        provinceIndex[en] = layer;
        const c = layer.getBounds().getCenter();
        provinceCenter[en] = { lat: c.lat, lng: c.lng };
        layer.on('mouseover', () => {
          if (State.selected === en) return;
          layer.setStyle({ weight: 2.4, color: '#7fe6ff', fillOpacity: 0.75 });
          layer.bringToFront();
        });
        layer.on('mouseout', () => { if (State.selected !== en) provincesLayer.resetStyle(layer); });
        layer.on('click', () => selectProvince(en));
        layer.bindTooltip(PROVINCES[en] ? PROVINCES[en].fa : en, { className: 'country-label', sticky: true });
      }
    });
    if (State.activeLayers.provinces) provincesLayer.addTo(map);
    buildLabels();
    applyOpacity();
    updateStatus();
    handleDeepLink();
  } catch (err) {
    console.error(err);
    toast('خطا در بارگذاری مرزها. اتصال اینترنت یا فایل داده را بررسی کنید.');
  } finally {
    if (ml) setTimeout(() => ml.classList.remove('show'), 300);
  }
}

function climateValue(p) {
  if (State.climateMode === 'temp') return p.t;
  if (State.climateMode === 'precip') return p.p;
  return p.elev;
}
function climateRange() {
  const vals = Object.values(PROVINCES).map(climateValue);
  return { min: Math.min(...vals), max: Math.max(...vals) };
}
function climateColor(v, min, max) {
  if (State.climateMode === 'temp') return tempColor(v, min, max);
  if (State.climateMode === 'precip') return precipColor(v, min, max);
  return elevColor(v, min, max);
}
function provStyle(f) {
  const en = f.properties.shapeName;
  if (State.activeLayers.climate && PROVINCES[en]) {
    const { min, max } = climateRange();
    return { fillColor: climateColor(climateValue(PROVINCES[en]), min, max), weight: 1, color: 'rgba(255,255,255,.35)', fillOpacity: 0.85 };
  }
  return { fillColor: '#2fb9d6', weight: 1.1, color: 'rgba(160,220,255,.55)', fillOpacity: 0.35 };
}

function buildLabels() {
  if (labelsLayer) map.removeLayer(labelsLayer);
  labelsLayer = L.layerGroup();
  Object.keys(PROVINCES).forEach(en => {
    const c = provinceCenter[en];
    if (!c) return;
    L.marker([c.lat, c.lng], {
      pane: 'labelsPane', interactive: false,
      icon: L.divIcon({ className: 'country-label', html: PROVINCES[en].fa, iconSize: [90, 16], iconAnchor: [45, 8] })
    }).addTo(labelsLayer);
  });
  labelsLayer.addTo(map);
}

function applyOpacity() {
  const o = +$('#opacityRange').value / 100;
  if (provincesLayer) provincesLayer.setStyle(() => ({ fillOpacity: State.activeLayers.climate ? 0.85 * o + 0.1 : 0.45 * o + 0.08 }));
  const lo = +$('#labelRange').value / 100;
  if (map && map.getPane('labelsPane')) map.getPane('labelsPane').style.opacity = lo;
}

/* ------------------------- لایه‌های نشانگر ----------------------------- */
function pin(color, emoji, cls) {
  return L.divIcon({
    className: 'marker-ico ' + (cls || ''),
    html: `<div style="background:${color};width:26px;height:26px;border-radius:9px;display:grid;place-items:center;font-size:14px;box-shadow:0 3px 8px rgba(0,0,0,.4)">${emoji}</div>`,
    iconSize: [26, 26], iconAnchor: [13, 13]
  });
}
function featureEmoji(type) {
  return type === 'رود' ? '〰️' : type === 'دریا' ? '🌊' : type === 'دریاچه' ? '💧'
       : type === 'جزیره' ? '🏝️' : type === 'کوه' ? '⛰️' : type === 'قله' ? '🏔️'
       : type === 'تالاب' ? '🦆' : '🏜️';
}

function buildMarkerLayers() {
  // مراکز استان‌ها
  capitalsLayer = L.layerGroup();
  Object.entries(PROVINCES).forEach(([en, p]) => {
    L.marker([p.lat, p.lng], { icon: pin('rgba(139,123,239,.92)', '🏙️') })
      .bindPopup(`<div class="pop-title">${p.cap}</div><div class="pop-sub">مرکز استان ${p.fa}</div>`)
      .on('click', () => selectProvince(en))
      .addTo(capitalsLayer);
  });

  // زیستگاه‌ها
  habitatsLayer = L.layerGroup();
  HABITATS.forEach(h => {
    L.marker([h.lat, h.lng], { icon: pin('rgba(53,193,125,.92)', h.emoji) })
      .bindPopup(`<div class="pop-title">${h.name}</div><div class="pop-sub">${h.type} · ${h.provinces.join('، ')}</div>`)
      .on('click', () => { markDiscovered('habitat', h.id); showHabitat(h); })
      .addTo(habitatsLayer);
  });

  // مناطق حفاظت‌شده
  protectedLayer = L.layerGroup();
  PROTECTED_AREAS.forEach(a => {
    L.marker([a.lat, a.lng], { icon: pin('rgba(242,181,68,.92)', '🛡️') })
      .bindPopup(`<div class="pop-title">${a.name}</div><div class="pop-sub">${a.type} · ${a.province}</div>`)
      .on('click', () => { markDiscovered('protected', a.name); showProtected(a); })
      .addTo(protectedLayer);
  });

  // عوارض طبیعی
  featuresLayer = L.layerGroup();
  NATURAL_FEATURES.forEach(n => {
    L.marker([n.lat, n.lng], { icon: pin('rgba(239,107,139,.92)', featureEmoji(n.type)) })
      .bindPopup(`<div class="pop-title">${n.name}</div><div class="pop-sub">${n.type}</div>`)
      .on('click', () => { markDiscovered('feature', n.name); showFeature(n); })
      .addTo(featuresLayer);
  });

  // رودها (خط چین نمادین)
  riversLayer = L.layerGroup();
  const riverLines = [
    [[31.0, 48.6], [31.6, 48.9], [32.2, 49.4]],   // کارون
    [[32.6, 50.9], [32.6, 51.6], [32.4, 52.2]],   // زاینده‌رود
    [[37.0, 49.4], [37.3, 49.7], [37.6, 50.2]],   // سفیدرود
    [[39.1, 45.3], [39.0, 45.6], [38.8, 46.2]]    // ارس
  ];
  riverLines.forEach(pts => L.polyline(pts, { color: '#4fb3ff', weight: 2.4, opacity: .75, dashArray: '5 5' }).addTo(riversLayer));

  // قله‌های ایران
  peaksLayer = L.layerGroup();
  PEAKS.forEach((pk, i) => {
    L.marker([pk.lat, pk.lng], { icon: pin('rgba(229,90,74,.95)', '🏔️', 'pulse-dot') })
      .bindPopup(`<div class="pop-title">${pk.name}</div><div class="pop-sub">ارتفاع ${fa(pk.elev)} متر · رشته‌کوه ${pk.range}</div>`)
      .on('click', () => showPeak(pk))
      .addTo(peaksLayer);
  });

  if (State.activeLayers.capitals) capitalsLayer.addTo(map);
  if (State.activeLayers.habitats) habitatsLayer.addTo(map);
  if (State.activeLayers.features) featuresLayer.addTo(map);
  if (State.activeLayers.rivers) riversLayer.addTo(map);
  if (State.activeLayers.protected) protectedLayer.addTo(map);
  if (State.activeLayers.peaks) peaksLayer.addTo(map);
}

/* --------------------------- انتخاب و پنل ------------------------------ */
function selectProvince(en) {
  if (State.quiz.mapActive) { checkMapAnswer(en); return; }
  const p = PROVINCES[en];
  if (!p) return;
  State.selected = en;
  if (provincesLayer) provincesLayer.eachLayer(l => provincesLayer.resetStyle(l));
  const lyr = provinceIndex[en];
  if (lyr) { lyr.setStyle({ fillColor: '#35c17d', weight: 2.4, color: '#8dffc4', fillOpacity: 0.7 }); lyr.bringToFront(); }
  if (provinceCenter[en]) map.flyTo([provinceCenter[en].lat, provinceCenter[en].lng], Math.max(map.getZoom(), 7), { duration: 0.8 });
  showProvince(en, p);
  closeSheet('sheetCompare');
}

function setInfo(kind, key, title, sub, text, view) {
  State.currentInfo = { kind, key, title, sub, text, view };
}

function showProvince(en, p) {
  State.selected = en;
  $('#ipTitle').textContent = p.fa;
  $('#ipSub').textContent = `استان · مرکز: ${p.cap} · ${p.region}`;
  $('#infopanel').classList.add('open');
  $('#stElev').textContent = fa(p.elev) + ' متر';

  const cl = monthlyClimate(p);
  const pop = p.pop ? (p.pop / 1e6).toFixed(2) + ' میلیون' : null;

  const body = `
    <div class="ip-hero">
      <span class="chip b">${p.climate}</span>
      <span class="chip">${p.region}</span>
      <span class="chip g">دوره اقلیم ۱۹۹۱–۲۰۲۰</span>
    </div>

    <div class="stat-grid">
      <div class="stat"><div class="k">مرکز استان</div><div class="v">${p.cap}</div></div>
      <div class="stat"><div class="k">مساحت</div><div class="v">${fa(p.area)} <small>کیلومتر مربع</small></div></div>
      <div class="stat"><div class="k">جمعیت (تقریب سرشماری)</div><div class="v">${pop ? pop + ' <small>نفر</small>' : NA}</div></div>
      <div class="stat"><div class="k">ارتفاع مرکز</div><div class="v">${fa(p.elev)} <small>متر</small></div></div>
      <div class="stat"><div class="k">مختصات</div><div class="v" style="font-size:13px">${faDec(p.lat, 2)}° N<br>${faDec(p.lng, 2)}° E</div></div>
      <div class="stat"><div class="k">میانگین دما</div><div class="v">${faDec(p.t, 1)} <small>°C</small></div></div>
      <div class="stat"><div class="k">میانگین بارش سالانه</div><div class="v">${fa(p.p)} <small>میلی‌متر</small></div></div>
      <div class="stat"><div class="k">همسایگان</div><div class="v" style="font-size:12.5px">${p.neighbors.length ? p.neighbors.join('، ') : NA}</div></div>
    </div>

    <div class="sec">جغرافیا</div>
    <p class="p">${p.geog}</p>
    <p class="p">${p.nature}</p>

    <div class="sec">زیستگاه‌ها</div>
    <div class="tags">${p.habitats.map(h => `<span class="tag gr">${h}</span>`).join('')}</div>

    <div class="sec">گونه‌های شاخص</div>
    <div class="tags">${p.species.map(s => `<span class="tag">${s}</span>`).join('')}</div>

    <div class="sec">مناطق حفاظت‌شده</div>
    ${p.protected.map(x => `<div class="li-row"><span class="dot"></span>${x}</div>`).join('')}

    <div class="sec">اهمیت محیط‌زیستی</div>
    <p class="p">${p.eco}</p>

    ${p.threats ? `<div class="sec">تهدیدهای محیط‌زیستی</div><div class="tags">${p.threats.map(t => `<span class="tag ro">${t}</span>`).join('')}</div>` : ''}

    <div class="sec">نمودار اقلیمی</div>
    <div class="chart-box">
      <h4>دمای ماهانه <span class="modeled">مدل‌سازی‌شده از میانگین سالانه</span></h4>
      <canvas id="chartTemp" height="150"></canvas>
    </div>
    <div class="chart-box">
      <h4>بارش ماهانه (میلی‌متر) <span class="modeled">مدل‌سازی‌شده</span></h4>
      <canvas id="chartPrecip" height="150"></canvas>
    </div>

    <div class="btnrow">
      <button class="btn primary" onclick="addToCompare('${en}')">افزودن به مقایسه</button>
      <button class="btn" onclick="showLineage('province','${en}')">شناسنامه داده</button>
    </div>
  `;
  $('#ipBody').innerHTML = body;
  drawTempChart(cl, p.fa);
  drawPrecipChart(cl, p.fa);

  const c = provinceCenter[en] || { lat: p.lat, lng: p.lng };
  setInfo('province', en, p.fa, `استان ${p.fa}`,
    `${p.fa}، استانی در منطقه ${p.region} ایران با مرکزیت ${p.cap}. اقلیم آن ${p.climate} است. مساحت ${fa(p.area)} کیلومتر مربع، میانگین دمای سالانه ${faDec(p.t, 1)} درجه سلسیوس و میانگین بارش سالانه ${fa(p.p)} میلی‌متر است.`,
    { lat: c.lat, lng: c.lng, zoom: Math.max(map.getZoom(), 7) });
  if (State.voice) speak(State.currentInfo.text);
}

function showHabitat(h) {
  $('#ipTitle').textContent = h.name;
  $('#ipSub').textContent = `زیستگاه · ${h.type} · ${h.provinces.join('، ')}`;
  $('#infopanel').classList.add('open');
  $('#ipBody').innerHTML = `
    <div class="ip-hero"><span class="chip g">${h.type}</span><span class="chip b">${h.emoji} زیستگاه ایران</span></div>
    <p class="p">${h.desc}</p>
    <div class="sec">اهمیت اکولوژیکی</div><p class="p">${h.importance}</p>
    <div class="sec">استان‌های دربرگیرنده</div>
    <div class="tags">${h.provinces.map(p => `<span class="tag">${p}</span>`).join('')}</div>
    <div class="sec">گونه‌های شاخص</div>
    <div class="tags">${h.species.map(s => `<span class="tag gr">${s}</span>`).join('')}</div>
    <div class="sec">تهدیدها</div><div class="tags">${h.threats.map(t => `<span class="tag ro">${t}</span>`).join('')}</div>
    <div class="sec">راهکارهای حفاظت</div>
    ${h.conservation.map(c => `<div class="li-row"><span class="dot"></span>${c}</div>`).join('')}
    <div class="btnrow">
      <button class="btn primary" onclick="addHabitatToCompare('${h.id}')">افزودن استان‌ها به مقایسه</button>
      <button class="btn" onclick="showLineage('habitat','${h.id}')">شناسنامه داده</button>
    </div>`;
  if (map) map.flyTo([h.lat, h.lng], 7, { duration: 0.9 });
  setInfo('habitat', h.id, h.name, `زیستگاه ${h.type}`,
    `${h.name}، از نوع ${h.type} در استان‌های ${h.provinces.join('، ')}. ${h.desc} ${h.importance}`,
    { lat: h.lat, lng: h.lng, zoom: 7 });
  if (State.voice) speak(State.currentInfo.text);
}

function showProtected(a) {
  $('#ipTitle').textContent = a.name;
  $('#ipSub').textContent = `${a.type} · استان ${a.province}`;
  $('#infopanel').classList.add('open');
  $('#ipBody').innerHTML = `
    <div class="ip-hero"><span class="chip b">${a.type}</span><span class="chip g">سال ثبت/تأسیس: ${fa(a.year)}</span></div>
    <p class="p">${a.note}</p>
    <div class="sec">دسته‌بندی حفاظتی</div>
    <p class="p">${a.type} — بر پایه نظام مناطق تحت مدیریت سازمان حفاظت محیط‌زیست.</p>
    <div class="sec">استان</div>
    <div class="tags"><span class="tag">${a.province}</span></div>
    <div class="sec">وضعیت ثبت</div>
    <p class="p">این محدوده در فهرست مناطق تحت مدیریت ثبت شده است و نمایش آن بر پایه داده‌های مرجع حفاظتی است.</p>
    <div class="btnrow">
      <button class="btn primary" onclick="addToCompare('${provinceKeyByFa(a.province)}')">مقایسه استان</button>
      <button class="btn" onclick="showLineage('protected','${a.name}')">شناسنامه داده</button>
    </div>`;
  if (map) map.flyTo([a.lat, a.lng], 9, { duration: 0.9 });
  setInfo('protected', a.name, a.name, `${a.type} · ${a.province}`,
    `${a.name}، ${a.type} در استان ${a.province}، ثبت‌شده در سال ${fa(a.year)}. ${a.note}`,
    { lat: a.lat, lng: a.lng, zoom: 9 });
  if (State.voice) speak(State.currentInfo.text);
}

function showFeature(n) {
  $('#ipTitle').textContent = n.name;
  $('#ipSub').textContent = `عارضه طبیعی · ${n.type}`;
  $('#infopanel').classList.add('open');
  $('#ipBody').innerHTML = `
    <div class="ip-hero"><span class="chip b">${n.type}</span>${n.elev ? `<span class="chip g">ارتفاع ${fa(n.elev)} متر</span>` : ''}</div>
    <p class="p">${n.desc}</p>
    <div class="sec">مختصات</div>
    <p class="p">${faDec(n.lat, 3)}° N — ${faDec(n.lng, 3)}° E</p>
    <div class="btnrow"><button class="btn" onclick="showLineage('feature','${n.name}')">شناسنامه داده</button></div>`;
  if (map) map.flyTo([n.lat, n.lng], Math.max(map.getZoom(), 7), { duration: 0.8 });
  setInfo('feature', n.name, n.name, n.type,
    `${n.name}، ${n.type} ایران. ${n.desc}`,
    { lat: n.lat, lng: n.lng, zoom: Math.max(map.getZoom(), 7) });
  if (State.voice) speak(State.currentInfo.text);
}

function showPeak(pk) {
  $('#ipTitle').textContent = 'قله ' + pk.name;
  $('#ipSub').textContent = `قله · رشته‌کوه ${pk.range}`;
  $('#infopanel').classList.add('open');
  $('#stElev').textContent = fa(pk.elev) + ' متر';
  $('#ipBody').innerHTML = `
    <div class="ip-hero"><span class="chip b">رشته‌کوه ${pk.range}</span><span class="chip g">ارتفاع ${fa(pk.elev)} متر</span></div>
    <div class="stat-grid">
      <div class="stat"><div class="k">ارتفاع</div><div class="v">${fa(pk.elev)} <small>متر</small></div></div>
      <div class="stat"><div class="k">رشته‌کوه</div><div class="v">${pk.range}</div></div>
      <div class="stat"><div class="k">عرض جغرافیایی</div><div class="v" style="font-size:13px">${faDec(pk.lat, 3)}° N</div></div>
      <div class="stat"><div class="k">طول جغرافیایی</div><div class="v" style="font-size:13px">${faDec(pk.lng, 3)}° E</div></div>
    </div>
    <div class="sec">درباره این قله</div>
    <p class="p">قله ${pk.name} با ارتفاع ${fa(pk.elev)} متر از سطح دریا، از ارتفاعات شاخص رشته‌کوه ${pk.range} در ایران است.</p>`;
  if (map) map.flyTo([pk.lat, pk.lng], Math.max(map.getZoom(), 9), { duration: 0.8 });
  setInfo('peak', pk.name, 'قله ' + pk.name, `رشته‌کوه ${pk.range}`,
    `قله ${pk.name} با ارتفاع ${fa(pk.elev)} متر از سطح دریا در رشته‌کوه ${pk.range} قرار دارد.`,
    { lat: pk.lat, lng: pk.lng, zoom: 9 });
  if (State.voice) speak(State.currentInfo.text);
}

function provinceKeyByFa(name) {
  return Object.keys(PROVINCES).find(k => PROVINCES[k].fa === name) || null;
}

/* ------------------------------- نمودارها ------------------------------ */
const charts = {};
function destroyChart(key) { if (charts[key]) { charts[key].destroy(); charts[key] = null; } }
function drawTempChart(cl, label) {
  destroyChart('temp');
  charts.temp = new Chart($('#chartTemp'), {
    type: 'line',
    data: { labels: MONTHS_FA, datasets: [{ label: label + ' (°C)', data: cl.temp, borderColor: '#f2b544', backgroundColor: 'rgba(242,181,68,.18)', fill: true, tension: .4, pointRadius: 2, borderWidth: 2 }] },
    options: chartOpts('°C')
  });
}
function drawPrecipChart(cl, label) {
  destroyChart('precip');
  charts.precip = new Chart($('#chartPrecip'), {
    type: 'bar',
    data: { labels: MONTHS_FA, datasets: [{ label: label + ' (mm)', data: cl.precip, backgroundColor: 'rgba(47,185,214,.55)', borderColor: '#2fb9d6', borderWidth: 1, borderRadius: 4 }] },
    options: chartOpts('mm')
  });
}
function chartOpts() {
  const ink = State.theme === 'dark' ? '#a9c0e0' : '#3a5578';
  const grid = State.theme === 'dark' ? 'rgba(120,180,240,.12)' : 'rgba(30,90,160,.12)';
  return {
    responsive: true, maintainAspectRatio: false,
    plugins: { legend: { labels: { color: ink, font: { family: 'Vazirmatn', size: 11 }, boxWidth: 12 } } },
    scales: {
      x: { ticks: { color: ink, font: { family: 'Vazirmatn', size: 9 } }, grid: { color: grid } },
      y: { ticks: { color: ink, font: { family: 'Vazirmatn', size: 10 } }, grid: { color: grid } }
    }
  };
}
function hbarOpts() {
  const ink = State.theme === 'dark' ? '#a9c0e0' : '#3a5578';
  const grid = State.theme === 'dark' ? 'rgba(120,180,240,.12)' : 'rgba(30,90,160,.12)';
  return {
    indexAxis: 'y', responsive: true, maintainAspectRatio: false,
    plugins: { legend: { display: false }, tooltip: { rtl: true, textDirection: 'rtl', titleFont: { family: 'Vazirmatn' }, bodyFont: { family: 'Vazirmatn' } } },
    scales: {
      x: { ticks: { color: ink, font: { family: 'Vazirmatn', size: 9 } }, grid: { color: grid } },
      y: { ticks: { color: ink, font: { family: 'Vazirmatn', size: 10 } }, grid: { display: false } }
    }
  };
}
function hbar(canvas, labels, data, color) {
  return new Chart($(canvas), {
    type: 'bar',
    data: { labels, datasets: [{ data, backgroundColor: color, borderRadius: 6, borderSkipped: false }] },
    options: hbarOpts()
  });
}

/* -------------------------------- جست‌وجو ------------------------------ */
function searchAll(q) {
  q = q.trim();
  if (!q) return [];
  const out = [];
  const push = (type, cat, emoji, title, sub, action) => out.push({ type, cat, emoji, title, sub, action });
  Object.entries(PROVINCES).forEach(([en, p]) => {
    if (p.fa.includes(q) || p.cap.includes(q) || p.climate.includes(q) || p.habitats.some(h => h.includes(q)) || p.species.some(s => s.includes(q))) {
      push('province', 'استان‌ها', '📍', p.fa, `مرکز: ${p.cap}`, () => selectProvince(en));
    }
    if (p.cap.includes(q) && !p.fa.includes(q)) push('city', 'شهرها', '🏙️', p.cap, `مرکز استان ${p.fa}`, () => selectProvince(en));
  });
  HABITATS.forEach(h => { if (h.name.includes(q) || h.type.includes(q) || h.species.some(s => s.includes(q))) push('habitat', 'زیستگاه‌ها', h.emoji, h.name, h.type, () => showHabitat(h)); });
  NATURAL_FEATURES.forEach(n => { if (n.name.includes(q) || n.type.includes(q)) push('feature', 'عوارض طبیعی', '⛰️', n.name, n.type, () => showFeature(n)); });
  PROTECTED_AREAS.forEach(a => { if (a.name.includes(q) || a.type.includes(q)) push('protected', 'مناطق حفاظت‌شده', '🛡️', a.name, `${a.type} · ${a.province}`, () => showProtected(a)); });
  PEAKS.forEach(pk => { if (pk.name.includes(q) || pk.range.includes(q)) push('peak', 'قله‌ها', '🏔️', pk.name, `ارتفاع ${fa(pk.elev)} متر`, () => showPeak(pk)); });
  return out.slice(0, 24);
}

function renderSuggest(list, q) {
  const box = $('#suggest');
  if (!q) {
    const hist = JSON.parse(localStorage.getItem('geoiran-hist') || '[]');
    if (!hist.length) { box.classList.remove('open'); return; }
    box.innerHTML = `<div class="s-cat">جست‌وجوهای اخیر</div>` +
      hist.map(h => `<div class="s-item" data-hist="${h}"><span class="em">🕘</span><span>${h}</span></div>`).join('');
    box.classList.add('open');
    $$('.s-item', box).forEach(el => el.onclick = () => { $('#search').value = el.dataset.hist; doSearch(el.dataset.hist); });
    return;
  }
  if (!list.length) { box.innerHTML = `<div class="s-cat">نتیجه‌ای یافت نشد</div>`; box.classList.add('open'); return; }
  const groups = {};
  list.forEach(r => (groups[r.cat] = groups[r.cat] || []).push(r));
  let html = '';
  Object.entries(groups).forEach(([cat, items]) => {
    html += `<div class="s-cat">${cat}</div>`;
    items.forEach(r => { r._id = 'r' + Math.random().toString(36).slice(2); html += `<div class="s-item" data-id="${r._id}"><span class="em">${r.emoji}</span><span>${r.title}</span><small>${r.sub}</small></div>`; });
  });
  box.innerHTML = html;
  box.classList.add('open');
  $$('.s-item', box).forEach(el => el.onclick = () => {
    const r = list.find(x => x._id === el.dataset.id);
    if (r) { r.action(); addHist(r.title); box.classList.remove('open'); }
  });
}
function doSearch(q) {
  const list = searchAll(q);
  if (list.length) { list[0].action(); addHist(list[0].title); toast(`نتیجه: ${list[0].title}`); }
  else toast('موردی پیدا نشد. عبارت دیگری را امتحان کنید.');
  $('#suggest').classList.remove('open');
}
function addHist(q) {
  let hist = JSON.parse(localStorage.getItem('geoiran-hist') || '[]');
  hist = [q, ...hist.filter(x => x !== q)].slice(0, 8);
  localStorage.setItem('geoiran-hist', JSON.stringify(hist));
}

/* ------------------------------- مقایسه -------------------------------- */
function fillCompareSelects() {
  const opts = Object.entries(PROVINCES).map(([en, p]) => `<option value="${en}">${p.fa}</option>`).join('');
  $('#cmpA').innerHTML = opts; $('#cmpB').innerHTML = opts;
  $('#cmpA').value = 'Gilan'; $('#cmpB').value = 'Yazd';
  const hopts = HABITATS.map(h => `<option value="${h.id}">${h.name}</option>`).join('');
  $('#cmpHA').innerHTML = hopts; $('#cmpHB').innerHTML = hopts;
  $('#cmpHA').value = HABITATS[0].id; $('#cmpHB').value = HABITATS[1] ? HABITATS[1].id : HABITATS[0].id;
}
function setCompareMode(mode) {
  State.compare.mode = mode;
  $$('#cmpSeg .seg-btn').forEach(b => b.classList.toggle('on', b.dataset.mode === mode));
  $('#cmpProvinceRow').style.display = mode === 'province' ? 'flex' : 'none';
  $('#cmpHabitatRow').style.display = mode === 'habitat' ? 'flex' : 'none';
  renderCompare();
}
function addToCompare(en) {
  if (!en || !PROVINCES[en]) { toast('استان موردنظر یافت نشد.'); return; }
  if (!State.compare.a) State.compare.a = en; else if (State.compare.a !== en) State.compare.b = en;
  setCompareMode('province');
  $('#cmpA').value = State.compare.a || 'Gilan';
  $('#cmpB').value = State.compare.b || 'Yazd';
  renderCompare();
  openSheet('sheetCompare');
}
function addHabitatToCompare(id) {
  const h = HABITATS.find(x => x.id === id);
  if (!h) return;
  const a = provinceKeyByFa(h.provinces[0]);
  const b = provinceKeyByFa(h.provinces[1]) || provinceKeyByFa(h.provinces[0]);
  State.compare.a = a; State.compare.b = b;
  $('#cmpA').value = a; $('#cmpB').value = b;
  setCompareMode('province');
  openSheet('sheetCompare');
}

function renderCompare() {
  if (State.compare.mode === 'habitat') return renderCompareHabitat();
  const a = PROVINCES[$('#cmpA').value], b = PROVINCES[$('#cmpB').value];
  const enA = $('#cmpA').value, enB = $('#cmpB').value;
  if (!a || !b) return;
  State.progress.discovered.compare = 1; markMission('m3'); saveProgress();

  const row = (label, va, vb) => {
    let tagA = '', tagB = '';
    if (typeof va === 'number' && typeof vb === 'number' && va !== vb) {
      const aWin = va > vb;
      tagA = `<span class="cmp-badge ${aWin ? 'win' : 'lose'}">${aWin ? 'برتر' : ''}</span>`;
      tagB = `<span class="cmp-badge ${!aWin ? 'win' : 'lose'}">${!aWin ? 'برتر' : ''}</span>`;
    }
    return `<tr><td>${label}</td><td>${va} ${tagA}</td><td>${vb} ${tagB}</td></tr>`;
  };

  const diffT = (a.t - b.t).toFixed(1);
  const diffP = a.p - b.p;
  const drier = a.p > b.p ? b.fa : a.fa;
  const wetter = a.p > b.p ? a.fa : b.fa;
  const hotter = a.t > b.t ? a.fa : b.fa;
  const analysis = `
    <div class="sec">تحلیل هوشمند جغرافیایی (بر پایه داده واقعی)</div>
    <p class="p">▪️ <b>${wetter}</b> بارش سالانه بیشتری دارد (اختلاف: ${fa(Math.abs(diffP))} میلی‌متر) و <b>${drier}</b> خشک‌تر است.</p>
    <p class="p">▪️ میانگین دمای <b>${hotter}</b> بالاتر است (اختلاف: ${faDec(Math.abs(+diffT), 1)} درجه سلسیوس).</p>
    <p class="p">▪️ اختلاف ارتفاع مراکز: ${fa(Math.abs(a.elev - b.elev))} متر (${a.elev > b.elev ? a.fa : b.fa} مرتفع‌تر است).</p>
    <p class="p">▪️ نوع زیستگاه: ${a.fa} → ${a.habitats.join('، ')} | ${b.fa} → ${b.habitats.join('، ')}.</p>
    <p class="p">▪️ عامل جغرافیایی: تفاوت اقلیم بیشتر ناشی از فاصله از دریا، ارتفاع و موقعیت نسبت به رشته‌کوه‌ها است.</p>`;

  $('#cmpResult').innerHTML = `
    <table class="cmp-table">
      <thead><tr><th>ویژگی</th><th>${a.fa}</th><th>${b.fa}</th></tr></thead>
      <tbody>
        ${row('مرکز استان', a.cap, b.cap)}
        ${row('منطقه', a.region, b.region)}
        ${row('مساحت (km²)', fa(a.area), fa(b.area))}
        ${row('جمعیت', fa(a.pop), fa(b.pop))}
        ${row('ویژگی اقلیمی', a.climate, b.climate)}
        ${row('میانگین دما (°C)', faDec(a.t, 1), faDec(b.t, 1))}
        ${row('میانگین بارش (mm)', fa(a.p), fa(b.p))}
        ${row('ارتفاع مرکز (m)', fa(a.elev), fa(b.elev))}
        ${row('نوع زیستگاه', a.habitats.join('، '), b.habitats.join('، '))}
        ${row('گونه شاخص', a.species.slice(0, 2).join('، '), b.species.slice(0, 2).join('، '))}
      </tbody>
    </table>
    ${analysis}
    <div class="btnrow"><button class="btn" onclick="showBoth('${enA}','${enB}')">نمایش هر دو روی نقشه</button></div>`;

  destroyChart('cmp');
  charts.cmp = new Chart($('#cmpChart'), {
    type: 'bar',
    data: {
      labels: ['دما (°C)', 'بارش ÷۱۰ (mm)'],
      datasets: [
        { label: a.fa, data: [a.t, a.p / 10], backgroundColor: 'rgba(47,185,214,.65)', borderRadius: 6 },
        { label: b.fa, data: [b.t, b.p / 10], backgroundColor: 'rgba(53,193,125,.65)', borderRadius: 6 }
      ]
    },
    options: chartOpts()
  });
}

function renderCompareHabitat() {
  const a = HABITATS.find(h => h.id === $('#cmpHA').value);
  const b = HABITATS.find(h => h.id === $('#cmpHB').value);
  if (!a || !b) return;
  State.progress.discovered.compare = 1; markMission('m3'); saveProgress();

  const cnt = h => ({ prov: h.provinces.length, species: h.species.length, threats: h.threats.length, cons: h.conservation.length });
  const ca = cnt(a), cb = cnt(b);
  const row = (label, va, vb) => {
    let tagA = '', tagB = '';
    if (typeof va === 'number' && typeof vb === 'number' && va !== vb) {
      const aWin = va > vb;
      tagA = `<span class="cmp-badge ${aWin ? 'win' : 'lose'}">${aWin ? 'بیشتر' : ''}</span>`;
      tagB = `<span class="cmp-badge ${!aWin ? 'win' : 'lose'}">${!aWin ? 'بیشتر' : ''}</span>`;
    }
    return `<tr><td>${label}</td><td>${va} ${tagA}</td><td>${vb} ${tagB}</td></tr>`;
  };
  $('#cmpResult').innerHTML = `
    <table class="cmp-table">
      <thead><tr><th>ویژگی</th><th>${a.emoji} ${a.name}</th><th>${b.emoji} ${b.name}</th></tr></thead>
      <tbody>
        ${row('نوع زیستگاه', a.type, b.type)}
        ${row('تعداد استان', fa(ca.prov), fa(cb.prov))}
        ${row('گونه‌های شاخص', fa(ca.species), fa(cb.species))}
        ${row('تعداد تهدیدها', fa(ca.threats), fa(cb.threats))}
        ${row('راهکارهای حفاظت', fa(ca.cons), fa(cb.cons))}
      </tbody>
    </table>
    <div class="sec">مقایسه توصیفی</div>
    <p class="p">▪️ <b>${a.name}</b>: ${a.importance}</p>
    <p class="p">▪️ <b>${b.name}</b>: ${b.importance}</p>
    <p class="p">▪️ تهدیدهای <b>${a.name}</b>: ${a.threats.join('، ')}.</p>
    <p class="p">▪️ تهدیدهای <b>${b.name}</b>: ${b.threats.join('، ')}.</p>`;

  destroyChart('cmp');
  charts.cmp = new Chart($('#cmpChart'), {
    type: 'bar',
    data: {
      labels: ['تعداد استان', 'گونه شاخص', 'تهدیدها', 'راهکارها'],
      datasets: [
        { label: a.name, data: [ca.prov, ca.species, ca.threats, ca.cons], backgroundColor: 'rgba(53,193,125,.65)', borderRadius: 6 },
        { label: b.name, data: [cb.prov, cb.species, cb.threats, cb.cons], backgroundColor: 'rgba(47,185,214,.65)', borderRadius: 6 }
      ]
    },
    options: chartOpts()
  });
}

function showBoth(a, b) {
  closeSheet('sheetCompare');
  if (provinceIndex[a]) provinceIndex[a].setStyle({ fillColor: '#2fb9d6', weight: 2.2, color: '#9fe4ff', fillOpacity: .7 });
  if (provinceIndex[b]) provinceIndex[b].setStyle({ fillColor: '#35c17d', weight: 2.2, color: '#8dffc4', fillOpacity: .7 });
  const ca = provinceCenter[a], cb = provinceCenter[b];
  if (ca && cb) map.flyToBounds(L.latLngBounds([ca.lat, ca.lng], [cb.lat, cb.lng]).pad(0.4), { duration: 1 });
}

/* -------------------------------- آزمون -------------------------------- */
/* --- حالت چندگزینه‌ای --- */
function startChoiceQuiz() {
  const all = [...QUIZ_QUESTIONS, ...QUIZ_EXTRA];
  State.quiz = { mode: 'choice', mapActive: false, task: null, order: shuffle(all.map((_, i) => i)), i: 0, score: 0, answered: false };
  State._quizPool = all;
  openSheet('sheetQuiz');
  setQuizMode('choice');
  renderQuiz();
}
function setQuizMode(mode) {
  State.quiz.mode = mode;
  $$('#quizSeg .seg-btn').forEach(b => b.classList.toggle('on', b.dataset.mode === mode));
}
function renderQuiz() {
  const q = State._quizPool[State.quiz.order[State.quiz.i]];
  $('#quizQ').textContent = `سؤال ${fa(State.quiz.i + 1)} از ${fa(State.quiz.order.length)}: ${q.q}`;
  $('#quizProgress').style.width = (State.quiz.i / State.quiz.order.length * 100) + '%';
  $('#quizOptions').innerHTML = q.options.map((o, i) => `<button class="quiz-opt" data-i="${i}"><span class="idx">${fa(i + 1)}</span><span>${o}</span></button>`).join('');
  $('#quizTip').classList.remove('show'); $('#quizNext').style.display = 'none';
  State.quiz.answered = false;
  $$('.quiz-opt').forEach(el => el.onclick = () => answerQuiz(+el.dataset.i, q));
}
function answerQuiz(i, q) {
  if (State.quiz.answered) return;
  State.quiz.answered = true;
  const opts = $$('.quiz-opt');
  opts[q.answer].classList.add('correct');
  if (i !== q.answer) opts[i].classList.add('wrong');
  else State.quiz.score++;
  $('#quizTip').innerHTML = `<b>نکته:</b> ${q.tip}`; $('#quizTip').classList.add('show');
  $('#quizScore').textContent = 'امتیاز: ' + fa(State.quiz.score);
  $('#quizNext').style.display = 'block';
  $('#quizNext').textContent = State.quiz.i < State.quiz.order.length - 1 ? 'سؤال بعدی' : 'پایان آزمون';
}
function nextQuiz() {
  if (State.quiz.i < State.quiz.order.length - 1) { State.quiz.i++; renderQuiz(); }
  else {
    const pct = Math.round(State.quiz.score / State.quiz.order.length * 100);
    $('#quizProgress').style.width = '100%';
    $('#quizQ').textContent = `پایان آزمون — امتیاز شما: ${fa(State.quiz.score)} از ${fa(State.quiz.order.length)} (${fa(pct)}٪)`;
    $('#quizOptions').innerHTML = `<p class="p">${pct >= 70 ? '🎉 عالی! تسلط خوبی به جغرافیای ایران داری.' : '📚 خوب بود؛ با مطالعه پنل اطلاعات می‌توانی بهتر شوی.'}</p>`;
    $('#quizTip').classList.remove('show'); $('#quizNext').style.display = 'none';
    if (pct > State.progress.quizBest) State.progress.quizBest = pct;
    State.progress.quizTotal++;
    saveProgress(); renderMissions();
  }
}

/* --- حالت مکان‌یابی روی نقشه --- */
let mapQuizBar = null;
function startMapQuiz() {
  closeSheet('sheetQuiz');
  const order = shuffle(MAP_TASKS.slice());
  State.quiz = { mode: 'map', mapActive: true, task: null, order, i: 0, score: 0, answered: false };
  showMapBar();
}
function showMapBar() {
  if (!mapQuizBar) {
    mapQuizBar = document.createElement('div');
    mapQuizBar.id = 'mapQuizBar';
    mapQuizBar.style.cssText = 'position:absolute;bottom:14px;left:50%;transform:translateX(-50%);z-index:900;display:flex;align-items:center;gap:12px;padding:12px 16px;border-radius:16px;max-width:92%;';
    mapQuizBar.className = 'glass';
    $('.map-area').appendChild(mapQuizBar);
  }
  const t = State.quiz;
  if (t.i >= t.order.length) {
    const pct = Math.round(t.score / t.order.length * 100);
    mapQuizBar.innerHTML = `<span>🎉 پایان آزمون مکان‌یابی — امتیاز ${fa(t.score)} از ${fa(t.order.length)} (${fa(pct)}٪)</span>
      <button class="btn" style="min-width:auto;padding:7px 14px" id="mqClose">بستن</button>`;
    $('#mqClose').onclick = endMapQuiz;
    if (pct > State.progress.quizBest) State.progress.quizBest = pct;
    State.progress.quizTotal++; saveProgress(); renderMissions();
    return;
  }
  t.task = t.order[t.i];
  mapQuizBar.innerHTML = `<span>📍 ${t.task.q}</span>
    <b style="color:var(--brand)">${fa(t.i + 1)}/${fa(t.order.length)} · امتیاز ${fa(t.score)}</b>
    <button class="btn" style="min-width:auto;padding:7px 14px" id="mqCancel">انصراف</button>`;
  $('#mqCancel').onclick = endMapQuiz;
}
function checkMapAnswer(en) {
  const t = State.quiz;
  if (!t.task) return;
  if (en === t.task.province) {
    t.score++; toast('✅ درست بود!');
    if (provinceIndex[en]) { provinceIndex[en].setStyle({ fillColor: '#35c17d', color: '#8dffc4', weight: 3 }); setTimeout(() => provincesLayer && provincesLayer.resetStyle(provinceIndex[en]), 900); }
  } else {
    toast(`❌ این ${PROVINCES[en] ? PROVINCES[en].fa : en} است؛ پاسخ درست: ${PROVINCES[t.task.province].fa}`);
    if (provinceIndex[t.task.province]) { provinceIndex[t.task.province].setStyle({ fillColor: '#f2b544', color: '#ffe0a0', weight: 3 }); setTimeout(() => provincesLayer && provincesLayer.resetStyle(provinceIndex[t.task.province]), 1200); }
  }
  t.i++;
  showMapBar();
}
function endMapQuiz() {
  State.quiz.mapActive = false;
  if (mapQuizBar) { mapQuizBar.remove(); mapQuizBar = null; }
  if (provincesLayer) provincesLayer.eachLayer(l => provincesLayer.resetStyle(l));
}

/* ------------------------- مأموریت‌ها و پیشرفت -------------------------- */
function markDiscovered(kind, id) {
  const arr = State.progress.discovered[kind];
  if (!arr.includes(id)) { arr.push(id); saveProgress(); checkMissions(); }
}
function checkMissions() {
  const d = State.progress.discovered;
  if (d.feature.length >= 5) markMission('m1');
  if (d.habitat.length >= 3) markMission('m2');
  if ((d.habitat.length + d.feature.length + d.protected.length >= 3)) markMission('m4');
  updateMissionDot();
}
function markMission(id) {
  if (!State.progress.missions[id]) { State.progress.missions[id] = true; toast('🏅 مأموریت انجام شد!'); saveProgress(); updateMissionDot(); }
}
function updateMissionDot() {
  const remaining = MISSIONS.filter(m => !State.progress.missions[m.id]).length;
  const dot = $('#missionDot');
  if (dot) dot.classList.toggle('on', remaining > 0);
}
function renderMissions() {
  const d = State.progress.discovered;
  const count = { m1: d.feature.length, m2: d.habitat.length, m3: d.compare, m4: (d.habitat.length + d.feature.length + d.protected.length) };
  $('#missionBody').innerHTML = `
    <div class="stat-grid" style="margin-bottom:16px">
      <div class="stat"><div class="k">بهترین امتیاز آزمون</div><div class="v">${fa(State.progress.quizBest)}٪</div></div>
      <div class="stat"><div class="k">تعداد آزمون‌ها</div><div class="v">${fa(State.progress.quizTotal)}</div></div>
      <div class="stat"><div class="k">زیستگاه کشف‌شده</div><div class="v">${fa(d.habitat.length)}</div></div>
      <div class="stat"><div class="k">عارضه کشف‌شده</div><div class="v">${fa(d.feature.length)}</div></div>
      <div class="stat"><div class="k">بازدید حفاظت‌شده</div><div class="v">${fa(d.protected.length)}</div></div>
      <div class="stat"><div class="k">مقایسه انجام‌شده</div><div class="v">${d.compare ? 'بله' : 'خیر'}</div></div>
    </div>
    ${MISSIONS.map(m => {
      const c = Math.min(count[m.id] || 0, m.target);
      const done = State.progress.missions[m.id];
      return `<div class="mission">
        <div class="m-ic">${done ? '✅' : '🎯'}</div>
        <div class="m-tx"><b>${m.title}</b><small>${m.goal}</small></div>
        <div class="m-bar">${fa(c)}/${fa(m.target)}</div>
      </div>`;
    }).join('')}
    <div class="btnrow">
      <button class="btn primary" onclick="closeSheet('sheetMission');startChoiceQuiz()">شروع آزمون</button>
      <button class="btn" onclick="resetProgress()">بازنشانی پیشرفت</button>
    </div>`;
}
function resetProgress() {
  State.progress = { missions: {}, quizBest: 0, quizTotal: 0, discovered: { habitat: [], feature: [], protected: [], compare: 0 } };
  saveProgress(); renderMissions(); updateMissionDot(); toast('پیشرفت بازنشانی شد.');
}

/* --------------------------- داشبورد آماری ------------------------------ */
function provArray() { return Object.entries(PROVINCES).map(([en, p]) => Object.assign({ en }, p)); }
function topBy(arr, key, n) { return arr.slice().sort((a, b) => b[key] - a[key]).slice(0, n); }

function renderStats() {
  const arr = provArray();
  const sum = (a, k) => a.reduce((s, x) => s + (x[k] || 0), 0);
  const avg = (a, k) => sum(a, k) / a.length;
  const kpis = [
    { n: fa(arr.length), l: 'استان' },
    { n: fa(Math.round(sum(arr, 'area'))), l: 'مساحت کل (km²)' },
    { n: faDec(sum(arr, 'pop') / 1e6, 1), l: 'جمعیت (میلیون)' },
    { n: fa(Math.round(avg(arr, 'p'))), l: 'میانگین بارش (mm)' },
    { n: faDec(avg(arr, 't'), 1), l: 'میانگین دما (°C)' },
    { n: fa(HABITATS.length), l: 'زیستگاه' },
    { n: fa(PROTECTED_AREAS.length), l: 'مناطق حفاظت‌شده' },
    { n: fa(PEAKS.length), l: 'قله بلند' }
  ];
  $('#kpiRow').innerHTML = kpis.map(k => `<div class="kpi"><div class="n">${k.n}</div><div class="l">${k.l}</div></div>`).join('');

  ['stArea', 'stPop', 'stPrecip', 'stTemp', 'stPeaks', 'stHabitat'].forEach(destroyChart);

  const t1 = topBy(arr, 'area', 10);
  charts.stArea = hbar('#stArea', t1.map(x => x.fa), t1.map(x => x.area), 'rgba(47,185,214,.7)');

  const t2 = topBy(arr, 'pop', 10);
  charts.stPop = hbar('#stPop', t2.map(x => x.fa), t2.map(x => x.pop), 'rgba(139,123,239,.7)');

  const t3 = topBy(arr, 'p', 10);
  charts.stPrecip = hbar('#stPrecip', t3.map(x => x.fa), t3.map(x => x.p), 'rgba(53,193,125,.7)');

  const t4 = topBy(arr, 't', 10);
  charts.stTemp = hbar('#stTemp', t4.map(x => x.fa), t4.map(x => x.t), 'rgba(242,181,68,.7)');

  charts.stPeaks = hbar('#stPeaks', PEAKS.map(x => x.name), PEAKS.map(x => x.elev), 'rgba(229,90,74,.7)');

  const types = {};
  HABITATS.forEach(h => types[h.type] = (types[h.type] || 0) + 1);
  charts.stHabitat = new Chart($('#stHabitat'), {
    type: 'doughnut',
    data: {
      labels: Object.keys(types),
      datasets: [{ data: Object.values(types), backgroundColor: ['#35c17d', '#f2b544', '#2fb9d6', '#8b7bef', '#ef6b8b'], borderWidth: 0 }]
    },
    options: {
      responsive: true, maintainAspectRatio: false, cutout: '58%',
      plugins: { legend: { position: 'bottom', labels: { color: State.theme === 'dark' ? '#a9c0e0' : '#3a5578', font: { family: 'Vazirmatn', size: 11 }, boxWidth: 12 } } }
    }
  });
}

/* --------------------------- منابع و راهنما ---------------------------- */
function renderSources() {
  const rows = Object.values(GEO_SOURCES).map(s => `
    <tr>
      <td><b>${s.title}</b><div style="color:var(--ink-3);font-size:11px">${s.org}</div></td>
      <td>${s.note}</td>
      <td>${s.precision || '—'}</td>
      <td>${s.updated}</td>
      <td><a href="${s.url}" target="_blank" rel="noopener">مشاهده منبع</a></td>
    </tr>`).join('');
  $('#sourcesBody').innerHTML = `
    <p class="p">GeoIran یک اطلس آموزشی است و همه اطلاعات نمایش‌داده‌شده دارای منبع، دوره آماری و شناسنامه داده هستند. قواعد اعتبارسنجی زیر در کل برنامه رعایت می‌شود:</p>
    <div class="li-row"><span class="dot"></span>هیچ عددی بدون منبع وارد نشده است.</div>
    <div class="li-row"><span class="dot"></span>داده تخمینی با داده اندازه‌گیری‌شده اشتباه نمی‌شود.</div>
    <div class="li-row"><span class="dot"></span>اگر داده‌ای در دسترس نباشد، صریحاً «داده موجود نیست» نمایش داده می‌شود.</div>
    <div class="li-row"><span class="dot"></span>اطلاعات آموزشی کتاب از اطلاعات تکمیلی پژوهشی جدا است.</div>
    <div class="sec">منابع اصلی داده</div>
    <table class="src-table">
      <thead><tr><th>منبع</th><th>کاربرد</th><th>دقت مکانی</th><th>به‌روزرسانی</th><th>پیوند</th></tr></thead>
      <tbody>${rows}</tbody>
    </table>
    <div class="sec">توجه علمی</div>
    <p class="p">دوره آماری اقلیم <b>۱۹۹۱ تا ۲۰۲۰</b> است و با وضعیت آب‌وهوای امروز یکی نیست. منحنی‌های ماهانه از میانگین سالانه مدل‌سازی شده‌اند و با برچسب «مدل‌سازی‌شده» مشخص شده‌اند.</p>`;
}

function showLineage(kind, key) {
  let title = '', dossier = '';
  if (kind === 'province' && PROVINCES[key]) {
    const p = PROVINCES[key];
    title = 'شناسنامه اقلیمی — ' + p.fa;
    dossier = [
      ['متغیر', 'میانگین بارش سالانه'], ['مقدار', fa(p.p) + ' میلی‌متر'],
      ['واحد', 'میلی‌متر'], ['دوره آماری', '۱۹۹۱ تا ۲۰۲۰'],
      ['منبع', 'CRU / World Bank CCKP'], ['تفکیک مکانی', 'درجه ۰٫۵'],
      ['دما', faDec(p.t, 1) + ' درجه سلسیوس'], ['ارتفاع مرکز', fa(p.elev) + ' متر']
    ];
  } else if (kind === 'habitat') {
    const h = HABITATS.find(x => x.id === key) || {};
    title = 'شناسنامه زیستگاه — ' + (h.name || '');
    dossier = [['گونه داده', 'زیستگاه'], ['منابع', 'UNEP-WCMC / Ramsar / OSM'], ['دقت مکانی', 'محدوده تقریبی'], ['وضعیت', 'بررسی‌شده']];
  } else if (kind === 'protected') {
    title = 'شناسنامه منطقه حفاظت‌شده — ' + key;
    dossier = [['نوع', 'منطقه تحت مدیریت'], ['منبع', 'UNEP-WCMC / سازمان محیط‌زیست'], ['دقت مکانی', 'مرز محدوده'], ['وضعیت', 'ثبت‌شده']];
  } else {
    title = 'شناسنامه عارضه — ' + key;
    dossier = [['نوع', 'عارضه طبیعی'], ['منبع', 'OpenStreetMap / Natural Earth'], ['دقت مکانی', 'برداری'], ['وضعیت', 'بررسی‌شده']];
  }
  $('#lineageBody').innerHTML = `<h4 style="margin:0 0 12px">${title}</h4>
    <div class="dossier">${dossier.map(d => `<div class="d"><div class="k">${d[0]}</div><div class="v">${d[1]}</div></div>`).join('')}</div>
    <p class="p" style="margin-top:14px">این شناسنامه برای شفافیت منبع و اعتبار داده نمایش داده می‌شود؛ مطابق قواعد اعتبارسنجی GeoIran.</p>`;
  openSheet('sheetLineage');
}

function renderGuide() {
  $('#guideBody').innerHTML = `
    <div class="li-row"><span class="dot"></span><b>انتخاب استان:</b> روی مرز هر استان کلیک کنید تا پنل اطلاعات و نمودارها باز شود.</div>
    <div class="li-row"><span class="dot"></span><b>نقشه پایه:</b> از دکمه 🌍 نوار بالا یکی از نقشه‌های تیره، روشن، رنگی، ماهواره، ناهمواری، دریا و خیابانی را انتخاب کنید.</div>
    <div class="li-row"><span class="dot"></span><b>لایه‌ها:</b> از منوی کناری هر لایه را روشن/خاموش کنید (زیستگاه‌ها، مناطق حفاظت‌شده، قله‌ها، لایه اقلیمی).</div>
    <div class="li-row"><span class="dot"></span><b>نقشه رنگی:</b> با روشن‌کردن لایه اقلیمی، رنگ استان‌ها بر اساس دما، بارش یا ارتفاع تغییر می‌کند.</div>
    <div class="li-row"><span class="dot"></span><b>جست‌وجو:</b> نام استان، شهر، زیستگاه، عارضه یا قله را بنویسید و نتیجه را انتخاب کنید.</div>
    <div class="li-row"><span class="dot"></span><b>داشبورد آماری:</b> با دکمه 📊 نمودارهای کشوری (مساحت، جمعیت، بارش، دما، قله‌ها و زیستگاه‌ها) را ببینید.</div>
    <div class="li-row"><span class="dot"></span><b>مقایسه:</b> دو استان یا دو زیستگاه را انتخاب و اطلاعات و نمودارشان را کنار هم ببینید.</div>
    <div class="li-row"><span class="dot"></span><b>آزمون:</b> با دکمه 🎯 آزمون چندگزینه‌ای یا مکان‌یابی روی نقشه بدهید.</div>
    <div class="li-row"><span class="dot"></span><b>ابزارها:</b> اندازه‌گیری فاصله، مختصات اشاره‌گر، نشانک‌گذاری، خواندن صوتی، چاپ/PDF و اشتراک‌گذاری از پنل ⋯ در دسترس است.</div>
    <div class="sec">نکات موبایل</div>
    <div class="li-row"><span class="dot"></span>در گوشی، منوی لایه‌ها با دکمه 📚 و پنل اطلاعات با بستن لایه‌ها مدیریت می‌شود.</div>
    <div class="li-row"><span class="dot"></span>نقشه از زوم لمسی و جابه‌جایی انگشتی پشتیبانی می‌کند.</div>
    <p class="p" style="margin-top:14px;color:var(--ink-3)">GeoIran · طراحی و برنامه‌نویسی: رایبد وظیفه‌شناس · بر پایه فصل‌های ۵ و ۶ مطالعات اجتماعی پایه هفتم.</p>`;
}

/* -------------------------- ابزار اندازه‌گیری --------------------------- */
let measurePts = [];
function toggleMeasure() {
  State.measure = !State.measure;
  $('#toolMeasure').classList.toggle('on', State.measure);
  if (measureLayer) { map.removeLayer(measureLayer); measureLayer = null; }
  measurePts = [];
  if (State.measure) { measureLayer = L.layerGroup().addTo(map); toast('دو نقطه روی نقشه انتخاب کنید.'); }
}
function onMapClick(e) {
  if (!State.measure) return;
  measurePts.push(e.latlng);
  L.circleMarker(e.latlng, { radius: 5, color: '#f2b544', fillColor: '#f2b544', fillOpacity: 1 }).addTo(measureLayer);
  if (measurePts.length === 2) {
    const [a, b] = measurePts;
    L.polyline([a, b], { color: '#f2b544', weight: 2.5, dashArray: '4 4' }).addTo(measureLayer);
    const d = turf.distance([a.lng, a.lat], [b.lng, b.lat], { units: 'kilometers' });
    $('#stCoord').textContent = `فاصله: ${faDec(d, 1)} کیلومتر`;
    toast(`فاصله اندازه‌گیری‌شده: ${faDec(d, 1)} کیلومتر`);
    measurePts = [];
  }
}

/* --------------------------- لایه اقلیمی ------------------------------- */
function toggleClimate(force) {
  State.activeLayers.climate = (typeof force === 'boolean') ? force : !State.activeLayers.climate;
  $('#scaleLegend').style.display = State.activeLayers.climate ? 'block' : 'none';
  if (provincesLayer) { provincesLayer.setStyle(provStyle); applyOpacity(); }
  if (State.activeLayers.climate) updateScaleLegend();
  renderChoroplethChips();
  syncLayerUI();
}
function setClimateMode(mode) {
  State.climateMode = mode;
  if (provincesLayer && State.activeLayers.climate) { provincesLayer.setStyle(provStyle); applyOpacity(); updateScaleLegend(); }
  renderChoroplethChips();
}
function climateUnit() {
  return State.climateMode === 'temp' ? '°C' : State.climateMode === 'precip' ? ' میلی‌متر' : ' متر';
}
function climateTitle() {
  return State.climateMode === 'temp' ? 'میانگین دمای سالانه'
       : State.climateMode === 'precip' ? 'میانگین بارش سالانه'
       : 'ارتفاع مرکز استان';
}
function updateScaleLegend() {
  const { min, max } = climateRange();
  $('#scaleBar').innerHTML = cssStops(State.climateMode).map(c => `<i style="background:${c}"></i>`).join('');
  $('#scaleMin').textContent = fa(Math.round(min)) + climateUnit();
  $('#scaleMid').textContent = fa(Math.round((min + max) / 2)) + climateUnit();
  $('#scaleMax').textContent = fa(Math.round(max)) + climateUnit();
  $('#scaleTitle').textContent = climateTitle();
}
function renderChoroplethChips() {
  const box = $('#choroplethChips');
  const wrap = $('#climateModes');
  if (wrap) wrap.style.display = State.activeLayers.climate ? 'block' : 'none';
  if (!box) return;
  const chips = [
    { m: 'temp', t: '🌡️ دما' },
    { m: 'precip', t: '🌧️ بارش' },
    { m: 'elev', t: '⛰️ ارتفاع' }
  ];
  box.innerHTML = chips.map(c => `<button class="chip-btn ${State.climateMode === c.m ? 'on' : ''}" data-mode="${c.m}">${c.t}</button>`).join('');
  $$('.chip-btn', box).forEach(b => b.onclick = () => {
    State.climateMode = b.dataset.mode;
    if (!State.activeLayers.climate) toggleClimate(true);
    else { if (provincesLayer) { provincesLayer.setStyle(provStyle); applyOpacity(); } updateScaleLegend(); renderChoroplethChips(); }
  });
}

/* ------------------------------ لایه‌ها UI ----------------------------- */
const LAYER_DEFS = [
  { key: 'provinces', ico: '🗺️', name: 'مرز استان‌ها', sub: '۳۱ استان ایران' },
  { key: 'capitals', ico: '🏙️', name: 'مراکز استان‌ها', sub: 'نقاط شهری' },
  { key: 'habitats', ico: '🐆', name: 'زیستگاه‌ها', sub: 'جنگل، کوه، بیابان، تالاب' },
  { key: 'protected', ico: '🛡️', name: 'مناطق حفاظت‌شده', sub: 'پارک ملی و پناهگاه' },
  { key: 'features', ico: '⛰️', name: 'عوارض طبیعی', sub: 'کوه‌ها، دریاها، جزایر' },
  { key: 'rivers', ico: '〰️', name: 'رودهای مهم', sub: 'کارون، زاینده‌رود…' },
  { key: 'peaks', ico: '🏔️', name: 'قله‌های ایران', sub: '۱۰ قله بلند' },
  { key: 'climate', ico: '🌦️', name: 'نقشه رنگی اقلیم', sub: 'دما / بارش / ارتفاع' }
];
function renderLayerUI() {
  $('#layerList').innerHTML = LAYER_DEFS.map(l => `
    <div class="layer-item ${State.activeLayers[l.key] ? 'on' : ''}" data-layer="${l.key}">
      <div class="li-ico">${l.ico}</div>
      <div class="li-txt"><b>${l.name}</b><small>${l.sub}</small></div>
      <div class="switch"></div>
    </div>`).join('');
  $$('.layer-item[data-layer]').forEach(el => el.onclick = () => toggleLayer(el.dataset.layer));
  renderChoroplethChips();
}
function toggleLayer(key) {
  if (key === 'climate') { toggleClimate(); return; }
  State.activeLayers[key] = !State.activeLayers[key];
  const on = State.activeLayers[key];
  const layerMap = { provinces: provincesLayer, capitals: capitalsLayer, habitats: habitatsLayer, protected: protectedLayer, features: featuresLayer, rivers: riversLayer, peaks: peaksLayer };
  const lyr = layerMap[key];
  if (lyr) on ? lyr.addTo(map) : map.removeLayer(lyr);
  if (key === 'provinces') { labelsLayer && (on ? labelsLayer.addTo(map) : map.removeLayer(labelsLayer)); }
  renderLayerUI(); updateStatus();
}
function syncLayerUI() {
  $$('.layer-item[data-layer]').forEach(el => el.classList.toggle('on', !!State.activeLayers[el.dataset.layer]));
}
function updateStatus() {
  const on = Object.entries(State.activeLayers).filter(([, v]) => v).length;
  $('#stLayers').textContent = `${fa(on)} لایه فعال`;
}

/* ------------------------------ نشانک‌ها ------------------------------- */
function addBookmark() {
  const ci = State.currentInfo;
  if (!ci) { toast('ابتدا یک استان یا عارضه را انتخاب کنید.'); return; }
  const bm = { id: 'bm' + Date.now(), kind: ci.kind, key: ci.key, title: ci.title, sub: ci.sub, view: ci.view };
  if (State.bookmarks.some(x => x.kind === ci.kind && x.key === ci.key)) { toast('این مورد قبلاً نشانک شده است.'); return; }
  State.bookmarks.unshift(bm);
  State.bookmarks = State.bookmarks.slice(0, 24);
  saveBookmarks(); renderBookmarks(); toast('🔖 نشانک ثبت شد.');
}
function removeBookmark(id) {
  State.bookmarks = State.bookmarks.filter(b => b.id !== id);
  saveBookmarks(); renderBookmarks();
}
function renderBookmarks() {
  const box = $('#bookmarkList');
  if (!box) return;
  if (!State.bookmarks.length) { box.innerHTML = '<div class="bm-empty">هنوز نشانکی ثبت نشده است.</div>'; return; }
  box.innerHTML = State.bookmarks.map(b => `
    <div class="bm-item" data-id="${b.id}">
      <span>🔖</span>
      <span style="flex:1;min-width:0"><b style="display:block;font-size:13px">${b.title}</b><small style="color:var(--ink-3);font-size:11px">${b.sub || ''}</small></span>
      <span class="bm-del" data-del="${b.id}">✕</span>
    </div>`).join('');
  $$('.bm-item', box).forEach(el => el.onclick = e => {
    if (e.target.dataset.del) { removeBookmark(e.target.dataset.del); return; }
    gotoBookmark(el.dataset.id);
  });
}
function gotoBookmark(id) {
  const b = State.bookmarks.find(x => x.id === id);
  if (!b) return;
  if (b.kind === 'province' && PROVINCES[b.key]) selectProvince(b.key);
  else if (b.kind === 'habitat') { const h = HABITATS.find(x => x.id === b.key); if (h) showHabitat(h); }
  else if (b.kind === 'protected') { const a = PROTECTED_AREAS.find(x => x.name === b.key); if (a) showProtected(a); }
  else if (b.kind === 'feature') { const n = NATURAL_FEATURES.find(x => x.name === b.key); if (n) showFeature(n); }
  else if (b.kind === 'peak') { const pk = PEAKS.find(x => x.name === b.key); if (pk) showPeak(pk); }
  else if (b.view) map.flyTo([b.view.lat, b.view.lng], b.view.zoom || 7, { duration: 0.8 });
}

/* ------------------------------ صوتی (TTS) ----------------------------- */
function speak(text) {
  if (!('speechSynthesis' in window)) { toast('خواندن صوتی در این مرورگر پشتیبانی نمی‌شود.'); return; }
  window.speechSynthesis.cancel();
  const u = new SpeechSynthesisUtterance(text);
  u.lang = 'fa-IR';
  u.rate = 0.98;
  u.pitch = 1;
  window.speechSynthesis.speak(u);
}
function toggleVoice() {
  State.voice = !State.voice;
  localStorage.setItem('geoiran-voice', State.voice ? '1' : '0');
  const tile = $('#voiceTileTx');
  if (tile) tile.textContent = 'راهنمای صوتی: ' + (State.voice ? 'روشن' : 'خاموش');
  $('#ipVoice').classList.toggle('on', State.voice);
  if (State.voice && State.currentInfo) speak(State.currentInfo.text);
  else if (!State.voice && 'speechSynthesis' in window) window.speechSynthesis.cancel();
  toast('خواندن صوتی ' + (State.voice ? 'روشن شد 🔊' : 'خاموش شد 🔇'));
}

/* --------------------------- چاپ و اشتراک ------------------------------ */
function doPrint() { window.print(); }
function shareCurrent() {
  const ci = State.currentInfo;
  let url = location.origin + location.pathname;
  if (ci) {
    const p = new URLSearchParams();
    if (ci.kind === 'province') p.set('p', ci.key);
    else if (ci.kind === 'habitat') p.set('h', ci.key);
    else if (ci.kind === 'protected') p.set('pr', ci.key);
    else if (ci.kind === 'feature') p.set('f', ci.key);
    else if (ci.kind === 'peak') p.set('k', ci.key);
    url += '?' + p.toString();
  }
  const done = () => toast('🔗 پیوند کپی شد.');
  if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(url).then(done).catch(() => prompt('پیوند:', url));
  else prompt('پیوند:', url);
}
function handleDeepLink() {
  const p = new URLSearchParams(location.search);
  if (p.get('p') && PROVINCES[p.get('p')]) selectProvince(p.get('p'));
  else if (p.get('h')) { const h = HABITATS.find(x => x.id === p.get('h')); if (h) showHabitat(h); }
  else if (p.get('pr')) { const a = PROTECTED_AREAS.find(x => x.name === p.get('pr')); if (a) showProtected(a); }
  else if (p.get('f')) { const n = NATURAL_FEATURES.find(x => x.name === p.get('f')); if (n) showFeature(n); }
  else if (p.get('k')) { const pk = PEAKS.find(x => x.name === p.get('k')); if (pk) showPeak(pk); }
}

/* --------------------------- مکان‌یابی من ------------------------------ */
function locateMe() {
  if (!navigator.geolocation) { toast('مکان‌یابی در این مرورگر پشتیبانی نمی‌شود.'); return; }
  toast('در حال یافتن موقعیت شما…');
  navigator.geolocation.getCurrentPosition(pos => {
    const lat = pos.coords.latitude, lng = pos.coords.longitude;
    if (locateMarker) map.removeLayer(locateMarker);
    if (locateCircle) map.removeLayer(locateCircle);
    locateCircle = L.circle([lat, lng], { radius: pos.coords.accuracy || 300, color: '#2fb9d6', weight: 1, fillColor: '#2fb9d6', fillOpacity: .12 }).addTo(map);
    locateMarker = L.marker([lat, lng], { icon: pin('#2fb9d6', '📍', 'pulse-dot') }).addTo(map).bindPopup('<div class="pop-title">موقعیت شما</div><div class="pop-sub">مکان تقریبی بر پایه GPS دستگاه</div>').openPopup();
    map.flyTo([lat, lng], Math.max(map.getZoom(), 10), { duration: 0.9 });
    toast('موقعیت شما روی نقشه نمایش داده شد.');
  }, () => toast('دسترسی به موقعیت مکانی ممکن نشد.'), { enableHighAccuracy: true, timeout: 10000 });
}

/* -------------------------------- پوسته -------------------------------- */
function applyTheme() {
  document.documentElement.setAttribute('data-theme', State.theme);
  $('#btnTheme').textContent = State.theme === 'dark' ? '🌙' : '☀️';
  $('meta[name=theme-color]').setAttribute('content', State.theme === 'dark' ? '#071022' : '#eef3fb');
  if (State.selected && PROVINCES[State.selected]) showProvince(State.selected, PROVINCES[State.selected]);
  if ($('#sheetStats').classList.contains('open')) renderStats();
  if ($('#sheetCompare').classList.contains('open')) renderCompare();
}
function toggleTheme() {
  State.theme = State.theme === 'dark' ? 'light' : 'dark';
  localStorage.setItem('geoiran-theme', State.theme);
  applyTheme();
}

/* ------------------------------- راه‌اندازی ----------------------------- */
function bindUI() {
  // جست‌وجو
  const sInput = $('#search');
  sInput.addEventListener('input', debounce(e => renderSuggest(searchAll(e.target.value), e.target.value), 160));
  sInput.addEventListener('focus', () => renderSuggest(searchAll(sInput.value), sInput.value));
  sInput.addEventListener('keydown', e => { if (e.key === 'Enter') doSearch(sInput.value); });
  document.addEventListener('click', e => {
    if (!e.target.closest('.search-wrap')) $('#suggest').classList.remove('open');
    if (!e.target.closest('.basemap-panel') && !e.target.closest('#btnBasemap')) $('#basemapPanel').classList.remove('open');
  });

  // دکمه‌های نوار بالا
  $('#btnTheme').onclick = toggleTheme;
  $('#btnCompare').onclick = () => { renderCompare(); openSheet('sheetCompare'); };
  $('#btnQuiz').onclick = startChoiceQuiz;
  $('#btnStats').onclick = () => { openSheet('sheetStats'); renderStats(); };
  $('#btnMission').onclick = () => { renderMissions(); openSheet('sheetMission'); };
  $('#btnMore').onclick = () => openSheet('sheetMore');
  $('#btnBasemap').onclick = () => { renderBasemapPanel(); $('#basemapPanel').classList.toggle('open'); };
  $('#btnSidebar').onclick = () => $('#sidebar').classList.toggle('collapsed');
  $('#ipClose').onclick = () => { $('#infopanel').classList.remove('open'); if (provincesLayer) provincesLayer.eachLayer(l => provincesLayer.resetStyle(l)); State.selected = null; };

  // نوار ابزار پنل اطلاعات
  $('#ipVoice').onclick = () => { if (!State.currentInfo) { toast('ابتدا یک مورد را انتخاب کنید.'); return; } State.voice = true; localStorage.setItem('geoiran-voice', '1'); $('#ipVoice').classList.add('on'); speak(State.currentInfo.text); };
  $('#ipPrint').onclick = doPrint;
  $('#ipBookmark').onclick = addBookmark;
  $('#ipShare').onclick = shareCurrent;

  // بستن پنل‌ها
  $$('[data-close]').forEach(b => b.onclick = () => closeSheet(b.dataset.close));
  $$('.sheet').forEach(s => s.addEventListener('click', e => { if (e.target === s) s.classList.remove('open'); }));

  // کنترل‌های نقشه
  $('#fabZoomIn').onclick = () => map.zoomIn();
  $('#fabZoomOut').onclick = () => map.zoomOut();
  $('#fabReset').onclick = () => { map.flyTo([32.4, 53.7], 5, { duration: .8 }); if (provincesLayer) provincesLayer.eachLayer(l => provincesLayer.resetStyle(l)); };
  $('#fabLocate').onclick = locateMe;
  $('#fabFull').onclick = () => { if (!document.fullscreenElement) document.documentElement.requestFullscreen && document.documentElement.requestFullscreen(); else document.exitFullscreen && document.exitFullscreen(); };

  // ابزارهای تحلیلی
  $('#toolMeasure').onclick = toggleMeasure;
  $('#toolCoord').onclick = () => { State.coord = !State.coord; $('#toolCoord').classList.toggle('on', State.coord); if (!State.coord) $('#stCoord').textContent = '—'; };
  $('#toolPeaks').onclick = () => toggleLayer('peaks');

  $('#opacityRange').oninput = applyOpacity;
  $('#labelRange').oninput = applyOpacity;

  // مقایسه
  $$('#cmpSeg .seg-btn').forEach(b => b.onclick = () => setCompareMode(b.dataset.mode));
  $('#cmpA').onchange = () => { State.compare.a = $('#cmpA').value; renderCompare(); };
  $('#cmpB').onchange = () => { State.compare.b = $('#cmpB').value; renderCompare(); };
  $('#cmpHA').onchange = renderCompare;
  $('#cmpHB').onchange = renderCompare;

  // آزمون
  $$('#quizSeg .seg-btn').forEach(b => b.onclick = () => {
    setQuizMode(b.dataset.mode);
    if (b.dataset.mode === 'map') startMapQuiz();
  });
  $('#quizNext').onclick = nextQuiz;

  // پنل ابزارهای بیشتر
  $$('.tool-tile[data-tool]').forEach(t => t.onclick = () => handleTool(t.dataset.tool));

  // کلیدهای میانبر
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') { $$('.sheet.open').forEach(s => s.classList.remove('open')); if (State.quiz.mapActive) endMapQuiz(); }
    if (e.key === '/' && document.activeElement !== sInput) { e.preventDefault(); sInput.focus(); }
    if (e.key === 't' || e.key === 'T') {
      if (document.activeElement.tagName !== 'INPUT') toggleTheme();
    }
  });
}

function handleTool(tool) {
  switch (tool) {
    case 'stats': closeSheet('sheetMore'); openSheet('sheetStats'); renderStats(); break;
    case 'bookmarks': closeSheet('sheetMore'); $('#sidebar').classList.remove('collapsed'); setTimeout(() => $('#bookmarkList').scrollIntoView({ behavior: 'smooth', block: 'center' }), 120); break;
    case 'sources': closeSheet('sheetMore'); renderSources(); openSheet('sheetSources'); break;
    case 'guide': closeSheet('sheetMore'); renderGuide(); openSheet('sheetGuide'); break;
    case 'voice': toggleVoice(); break;
    case 'print': doPrint(); break;
    case 'share': shareCurrent(); break;
    case 'full': if (!document.fullscreenElement) document.documentElement.requestFullscreen && document.documentElement.requestFullscreen(); else document.exitFullscreen && document.exitFullscreen(); break;
  }
}

function boot() {
  State.theme = State.theme === 'light' ? 'light' : 'dark';
  applyTheme();
  fillCompareSelects();
  renderLayerUI();
  bindUI();
  updateStatus();
  renderBookmarks();
  updateMissionDot();
  const vt = $('#voiceTileTx'); if (vt) vt.textContent = 'راهنمای صوتی: ' + (State.voice ? 'روشن' : 'خاموش');
  if (State.voice) $('#ipVoice').classList.add('on');
  initMap();
  if (window.innerWidth < 980) $('#sidebar').classList.add('collapsed');
  // مخفی‌کردن لودر با نوار پیشرفت
  const bar = $('#loadBar');
  if (bar) { bar.style.width = '100%'; }
  setTimeout(() => {
    $('#loader').classList.add('hide');
    setTimeout(() => { const l = $('#loader'); if (l) l.style.display = 'none'; }, 700);
    if (map) map.invalidateSize();
    toast('به GeoIran خوش آمدید! روی استان‌ها کلیک کنید 🗺️', 3600);
  }, 1100);
}

window.addEventListener('DOMContentLoaded', boot);

/* توابع مورد استفاده در HTML درون‌خطی */
window.selectProvince = selectProvince;
window.showHabitat = showHabitat;
window.showProtected = showProtected;
window.showFeature = showFeature;
window.showPeak = showPeak;
window.addToCompare = addToCompare;
window.addHabitatToCompare = addHabitatToCompare;
window.showLineage = showLineage;
window.showBoth = showBoth;
window.closeSheet = closeSheet;
window.startChoiceQuiz = startChoiceQuiz;
window.resetProgress = resetProgress;
