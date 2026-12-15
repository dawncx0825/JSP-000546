import JSP546.TightCore
namespace JSP546.Tight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check14 : check 14 [3003, 1, 2, 3, 1, 5, 6, 7, 2, 1, 10, 11, 3, 13] [6, 7, 5, 8, 4, 9, 3, 10, 2, 11, 1, 12, 0, 13] = true := by decide +kernel
#print axioms check14
end JSP546.Tight
