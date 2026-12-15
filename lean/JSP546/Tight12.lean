import JSP546.TightCore
namespace JSP546.Tight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check12 : check 12 [77, 1, 2, 3, 1, 5, 6, 7, 2, 1, 10, 11] [5, 6, 4, 7, 3, 8, 2, 9, 1, 10, 0, 11] = true := by decide +kernel
#print axioms check12
end JSP546.Tight
