import JSP546.TightCore
namespace JSP546.Tight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check17 : check 17 [1430, 1, 2, 3, 1, 5, 6, 7, 2, 1, 10, 11, 3, 13, 14, 15, 1] [8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15, 0, 16] = true := by decide +kernel
#print axioms check17
end JSP546.Tight
