import JSP546.CenterCore
namespace JSP546.Center
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check8 : check 8 = true := by decide +kernel
#print axioms check8
theorem check9 : check 9 = true := by decide +kernel
#print axioms check9
theorem check10 : check 10 = true := by decide +kernel
#print axioms check10
theorem check11 : check 11 = true := by decide +kernel
#print axioms check11
end JSP546.Center
