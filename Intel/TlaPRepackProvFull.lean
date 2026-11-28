-- SPDX-License-Identifier: Apache-2.0
module

public import Intel.TlaPRepackProvSrc

@[expose] public section

/-!
# Full source census of the half-up block

The producer block at PCs 1269-1335 is transcribed as 67 events. Prepending
it to `prefillPEvents` and re-running the source trace leaves no initial-state
words among the 512 add sources:

* 140 are earlier `addHigh` results;
* 372 are opaque producer outputs (`other`), all in the PCs 1269-1335 block
  or the PC 1375 exponential.

This closes the static P producer census; the values of the opaque outputs
are governed by the MUFU/ALU models.
-/

namespace IntelGpu

/-- The 67 writer events of PCs 1269-1335. -/
def prefillProducerEvents : List PEvent :=
  [.other 1269 22 0 16, .other 1270 33 0 16, .other 1271 35 0 16,
   .other 1272 39 0 16, .other 1273 30 0 16, .other 1274 34 0 16,
   .other 1275 32 0 16, .other 1276 14 0 16, .other 1277 17 0 16,
   .other 1278 22 0 16, .other 1279 28 0 16, .other 1280 42 0 16,
   .other 1281 26 0 16, .other 1282 18 0 16, .other 1283 29 0 16,
   .other 1284 24 0 16, .other 1285 40 0 16, .other 1286 10 0 16,
   .other 1287 20 0 16, .other 1288 16 0 16, .other 1289 12 0 16,
   .other 1290 35 0 16, .other 1291 31 0 16, .other 1292 33 0 16,
   .other 1293 13 0 16, .other 1294 38 0 16, .other 1295 8 0 16,
   .other 1296 46 0 16, .other 1297 41 0 16, .other 1298 30 0 16,
   .other 1299 21 0 16, .other 1300 27 0 16, .other 1301 19 0 16,
   .other 1302 47 0 16, .other 1303 34 0 16, .other 1304 43 0 16,
   .other 1305 32 0 16, .other 1306 58 0 16, .other 1307 48 0 16,
   .other 1308 45 0 16, .other 1309 14 0 16, .other 1310 17 0 16,
   .other 1311 25 0 16, .other 1312 16 0 16, .other 1313 49 0 16,
   .other 1314 37 0 16, .other 1315 23 0 16, .other 1316 18 0 16,
   .other 1317 15 0 16, .other 1318 29 0 16, .other 1319 11 0 16,
   .other 1320 21 0 16, .other 1321 10 0 16, .other 1322 12 0 16,
   .other 1323 44 0 16, .none 1324, .other 1325 26 0 16,
   .other 1326 31 0 16, .other 1327 36 0 16, .none 1328,
   .other 1329 28 0 16, .other 1330 13 0 16, .none 1331,
   .other 1332 27 0 16, .none 1333, .other 1334 8 0 16, .none 1335]

set_option maxRecDepth 1000000 in
theorem prefillProducerEvents_length : prefillProducerEvents.length = 67 := by decide

/-- Producer events followed by the repack slice. -/
def prefillAllEvents : List PEvent := prefillProducerEvents ++ prefillPEvents

set_option maxRecDepth 1000000 in
theorem prefillAllEvents_length : prefillAllEvents.length = 131 := by decide

/-- Add-event indices in `prefillAllEvents`. -/
def prefillAllAddIndices : List Nat := prefillAddIndices.map (fun i => i + 67)

/-- Provenance of the high source word of lane `lane` of the add at index
`idx` in `prefillAllEvents`. -/
def addSourceKindAll (idx lane : Nat) : PProv :=
  match prefillAllEvents.getD idx (.none 0) with
  | .add _ _ src =>
      provTrace (prefillAllEvents.take idx).reverse (src + lane / 8) (2 * (lane % 8) + 1)
  | _ => .init 0 0

/-- The 512 add sources against the extended event list. -/
def prefillAllAddSourceProvs : List PProv :=
  prefillAllAddIndices.flatMap (fun idx =>
    (List.range 16).map (fun lane => addSourceKindAll idx lane))

set_option maxRecDepth 1000000 in
theorem prefillAllAddSourceProvs_length : prefillAllAddSourceProvs.length = 512 := by
  decide

set_option maxRecDepth 1000000 in
/-- No add source is an initial-state word after including the producer block. -/
theorem prefillAllAddSourceProvs_init :
    (prefillAllAddSourceProvs.filter (fun p => match p with
      | .init _ _ => true | _ => false)).length = 0 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillAllAddSourceProvs_addHigh :
    (prefillAllAddSourceProvs.filter (fun p => match p with
      | .addHigh _ _ _ => true | _ => false)).length = 140 := by
  decide

set_option maxRecDepth 1000000 in
theorem prefillAllAddSourceProvs_other :
    (prefillAllAddSourceProvs.filter (fun p => match p with
      | .other _ => true | _ => false)).length = 372 := by
  decide

/-- The producer PCs appearing in the census (1269-1335 plus 1375). -/
def prefillProducerPcs : List Nat :=
  [1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280,
   1281, 1282, 1283, 1284, 1285, 1286, 1287, 1288, 1289, 1290, 1291, 1292,
   1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304,
   1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312, 1313, 1314, 1315, 1316,
   1317, 1318, 1319, 1320, 1321, 1322, 1323, 1325, 1326, 1327, 1329, 1330,
   1332, 1334, 1375]

set_option maxRecDepth 1000000 in
/-- Every opaque source is one of the producer PCs. -/
theorem prefillAllAddSourceProvs_pcs :
    (prefillAllAddSourceProvs.filterMap (fun p => match p with
      | .other pc => some pc | _ => none)).all
      (fun pc => prefillProducerPcs.contains pc) = true := by
  decide

end IntelGpu
