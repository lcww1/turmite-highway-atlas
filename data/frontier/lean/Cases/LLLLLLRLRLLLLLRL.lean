import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨274,-263,14,6⟩,0x79fbffefffffffffffffc,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 324164536
def period : Nat := 724

def a0 : Packed := ⟨(274,-260),.south,0x20a0100000f0302000103000000020a02080a0d0d0a0c0d0600000002040d0f0002000f010f0805000000020205050505040402020000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(276,-260),.south,0x20a0100000f0302000204000000020a02080a0d0d0a0e110800000002040d0f0002000f0319110600000002020505050504060c0c0200000000000000000000020202020000000000000000000000000000⟩
def a128 : Packed := ⟨(280,-262),.south,0x20a010000100406040204000000020a02080e13101013110800000002040d0f04080411041a110600000002020505070906060c0c0200000000000000000202020202020000000000000000000000000000⟩
def a192 : Packed := ⟨(284,-260),.south,0x20a010000100406040204000000030b030a0f1310101311080000000307111509090411041a110600000005090d0b090906060c0c0200000000040402020202020202020000000000000000000000000000⟩
def a256 : Packed := ⟨(286,-260),.north,0x20a010000100406040204000000060e050c0f131010131108000000071118180b090411041a11060001030d0f0f0d090906060c0c0200000202050502020202020202020000000000000000000000000000⟩
def a320 : Packed := ⟨(282,-262),.north,0x2040c0300001004060402040000020910070d0f1310101311080000020911181a0d090411041a11060002040d0f10130e0906060c0c0200000202050608090402020202020000000000020202020000000000⟩
def a384 : Packed := ⟨(280,-262),.south,0x2040c0300001004060402040000020910070d101412121311080000020911181c11100b13041a11060002040d111417150e06060c0c0200000204090909090402020202020000000202020202020000000000⟩
def a448 : Packed := ⟨(284,-262),.south,0x2040c0300001004060402040000020910070d101412121311080000040b121a1f13100b13041a110600040a1315191b160e06060c0c020000060a0d0b0b0b0402020202020000000404020202020000000000⟩
def a512 : Packed := ⟨(286,-260),.south,0x2040c0300001004060402040001030910070d101412121311080001070d141c1f13100b13041a110602091118181b1b160e06060c0c0202040d0f0f0d0b0b0402020202020002020505020202020000000000⟩
def a576 : Packed := ⟨(278,-262),.south,0x2040c0300001004060402040002040c13070d1014121213110800020a11171d1f13110c15061a1106020a12181a1d1c170f090a0e0c0202040d0f10120f0b0402040402020002020505050502020000000000⟩
def a640 : Packed := ⟨(278,-260),.north,0x2040c0300001004060402040002040c13070d1014141415130800020a11171d1f13110e190a1c1106020a12181a1d1c1715110c0e0c0202040d0f10120f0d0c0a060402020002020505050504040202000000⟩
def a704 : Packed := ⟨(280,-262),.south,0x2040c0300001004060402040002040c13070d1014141416140800020a11171d1f1312102113201306020a12181a1d1d1a191a14110e0202040d0f1012100e0e0c060402020002020505050504040202000000⟩
def a724 : Packed := ⟨(276,-262),.south,0x2040c0300001004060402040002040c13070d1014141416140800020a11171d1f1312102113201306020a12181a1d1d1a1c1d16130e0202040d0f1012100f110f080502020002020505050504040202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a512 64 := Zone.leg (by decide +kernel)
theorem part512 : band.Leg a512 a576 64 := Zone.leg (by decide +kernel)
theorem part576 : band.Leg a576 a640 64 := Zone.leg (by decide +kernel)
theorem part640 : band.Leg a640 a704 64 := Zone.leg (by decide +kernel)
theorem part704 : band.Leg a704 a724 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a724 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320))) (Zone.Leg.append (Zone.Leg.append part384 (Zone.Leg.append part448 part512)) (Zone.Leg.append part576 (Zone.Leg.append part640 part704))))
theorem closes : band.checked a0 a724 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLLRL.blank_if_entry
