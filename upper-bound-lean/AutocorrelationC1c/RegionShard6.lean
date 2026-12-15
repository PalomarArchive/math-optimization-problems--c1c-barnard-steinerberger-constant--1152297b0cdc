module

public import AutocorrelationC1c.RegionCheckCore

@[expose] public section

namespace AutocorrelationC1c

theorem regionPhi_ok_6 : verifyRegionPhi 6 = true := by decide

theorem regionGLo_6_0 : verifyRegionGChunk 6 (dualRegions[6]!).aLoNum 0 = true := by decide
theorem regionGLo_6_1 : verifyRegionGChunk 6 (dualRegions[6]!).aLoNum 64 = true := by decide
theorem regionGLo_6_2 : verifyRegionGChunk 6 (dualRegions[6]!).aLoNum 128 = true := by decide
theorem regionGLo_6_3 : verifyRegionGChunk 6 (dualRegions[6]!).aLoNum 192 = true := by decide
theorem regionGLo_6_4 : verifyRegionGChunk 6 (dualRegions[6]!).aLoNum 256 = true := by decide
theorem regionGLo_6_5 : verifyRegionGChunk 6 (dualRegions[6]!).aLoNum 320 = true := by decide
theorem regionGLo_ok_6 : verifyRegionGAll 6 (dualRegions[6]!).aLoNum = true := by
  simp [verifyRegionGAll, regionGLo_6_0, regionGLo_6_1, regionGLo_6_2, regionGLo_6_3, regionGLo_6_4, regionGLo_6_5]

theorem regionGHi_6_0 : verifyRegionGChunk 6 (dualRegions[6]!).aHiNum 0 = true := by decide
theorem regionGHi_6_1 : verifyRegionGChunk 6 (dualRegions[6]!).aHiNum 64 = true := by decide
theorem regionGHi_6_2 : verifyRegionGChunk 6 (dualRegions[6]!).aHiNum 128 = true := by decide
theorem regionGHi_6_3 : verifyRegionGChunk 6 (dualRegions[6]!).aHiNum 192 = true := by decide
theorem regionGHi_6_4 : verifyRegionGChunk 6 (dualRegions[6]!).aHiNum 256 = true := by decide
theorem regionGHi_6_5 : verifyRegionGChunk 6 (dualRegions[6]!).aHiNum 320 = true := by decide
theorem regionGHi_ok_6 : verifyRegionGAll 6 (dualRegions[6]!).aHiNum = true := by
  simp [verifyRegionGAll, regionGHi_6_0, regionGHi_6_1, regionGHi_6_2, regionGHi_6_3, regionGHi_6_4, regionGHi_6_5]

end AutocorrelationC1c
