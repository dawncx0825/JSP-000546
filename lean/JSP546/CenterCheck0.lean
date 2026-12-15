import JSP546.CenterCore
namespace JSP546.Center
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check0 : check 0 = true := by decide +kernel
#print axioms check0
theorem check1 : check 1 = true := by decide +kernel
#print axioms check1
theorem check2 : check 2 = true := by decide +kernel
#print axioms check2
theorem check3 : check 3 = true := by decide +kernel
#print axioms check3
end JSP546.Center
