import JSP546.TightCore
namespace JSP546.Tight
set_option maxHeartbeats 1000000000
set_option maxRecDepth 8000
theorem check20 : check 20 [230945,1,2,3,1,5,6,7,2,1,10,11,3,13,14,15,1,17,2,19]
    [9,10,8,11,7,12,6,13,5,14,4,15,3,16,2,17,1,18,0,19] = true := by decide +kernel
#print axioms check20
end JSP546.Tight
