module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_4 : verifyRegionPhi 4 = true := by decide

theorem regionGLo_4_0 : verifyRegionGChunk 4 (dualRegions[4]!).aLoNum 0 = true := by decide
theorem regionGLo_4_1 : verifyRegionGChunk 4 (dualRegions[4]!).aLoNum 64 = true := by decide
theorem regionGLo_4_2 : verifyRegionGChunk 4 (dualRegions[4]!).aLoNum 128 = true := by decide
theorem regionGLo_4_3 : verifyRegionGChunk 4 (dualRegions[4]!).aLoNum 192 = true := by decide
theorem regionGLo_4_4 : verifyRegionGChunk 4 (dualRegions[4]!).aLoNum 256 = true := by decide
theorem regionGLo_4_5 : verifyRegionGChunk 4 (dualRegions[4]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_4 : verifyRegionGAll 4 (dualRegions[4]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_4_0, regionGLo_4_1, regionGLo_4_2, regionGLo_4_3, regionGLo_4_4, regionGLo_4_5]

theorem regionGHi_4_0 : verifyRegionGChunk 4 (dualRegions[4]!).aHiNum 0 = true := by decide
theorem regionGHi_4_1 : verifyRegionGChunk 4 (dualRegions[4]!).aHiNum 64 = true := by decide
theorem regionGHi_4_2 : verifyRegionGChunk 4 (dualRegions[4]!).aHiNum 128 = true := by decide
theorem regionGHi_4_3 : verifyRegionGChunk 4 (dualRegions[4]!).aHiNum 192 = true := by decide
theorem regionGHi_4_4 : verifyRegionGChunk 4 (dualRegions[4]!).aHiNum 256 = true := by decide
theorem regionGHi_4_5 : verifyRegionGChunk 4 (dualRegions[4]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_4 : verifyRegionGAll 4 (dualRegions[4]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_4_0, regionGHi_4_1, regionGHi_4_2, regionGHi_4_3, regionGHi_4_4, regionGHi_4_5]

end AutocorrelationC1c
