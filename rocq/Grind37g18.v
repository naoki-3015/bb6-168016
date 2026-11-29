(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69ad. *)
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
               Grind37e102 Grind37e117 Grind37g17.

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

Lemma CASCADE69ad : forall w,
  hsteps (HB [756791; 87847; 44783; 19103; 11307; 2127; 1193; 293; 170; 20; 0] 1225999 1 518846 ((1, 1) :: repeat (1, 2) 4400766 ++ (63496946, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [756791; 87847; 44783; 19103; 11307; 2127; 1193; 293; 170; 20; 0] 1226000 1 518847 (repeat (1, 2) 4400766 ++ (63496946, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 867: P POP *)
  rewrite NUM69X125.
  rewrite NUM69X126.
  apply (sPOP1 [756791; 87847; 44783; 19103; 11307; 2127; 1193; 293; 170; 20; 0] 1225999 518846 (repeat (1, 2) 4400766 ++ (63496946, 2) :: (1, 1) :: repeat (1, 2) 148658564 ++ (4737305380, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69ae: steps 868-868 of the CASCADE69 chain. *)
