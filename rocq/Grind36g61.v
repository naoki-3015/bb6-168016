(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68de. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind36s Grind36g60.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE68de : forall w,
  hsteps (HB [1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 1674961 1 3 (repeat (1, 2) 9181944 ++ (6445160, 2) :: (1, 1) :: repeat (1, 2) 58702176 ++ (21381879, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 10856905 1 18363891 ((6445160, 2) :: (1, 1) :: repeat (1, 2) 58702176 ++ (21381879, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  rewrite S68rde1.
  rewrite S68rde2.
  (* step 3524: M pop12 (9181944,) *)
  apply (pop12 9181944 [1852879; 1143805; 224399; 127988; 12326; 1234; 407; 257; 35; 20; 0] 1674961 3 ((6445160, 2) :: (1, 1) :: repeat (1, 2) 58702176 ++ (21381879, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); exact S68rde3.
Qed.

(* CASCADE68df: steps 3525-3531 of the CASCADE68 chain. *)
