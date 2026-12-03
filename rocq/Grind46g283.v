(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78pz. *)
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
               Grind46g282.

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

Lemma CASCADE78pz : forall w,
  hsteps (HB [39707; 28719; 6435; 3238; 49; 14; 5] 4951 1 3 (repeat (1, 2) 164796 ++ (349178, 2) :: (1, 1) :: repeat (1, 2) 1651427 ++ (1011835, 2) :: (1, 1) :: repeat (1, 2) 7679103 ++ (4744159, 2) :: (1, 1) :: repeat (1, 2) 37326663 ++ (80498266, 2) :: (1, 1) :: repeat (1, 2) 1236684277 ++ (18415887808, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [39707; 28719; 6435; 3238; 49; 14; 5] 169747 1 329595 ((349178, 2) :: (1, 1) :: repeat (1, 2) 1651427 ++ (1011835, 2) :: (1, 1) :: repeat (1, 2) 7679103 ++ (4744159, 2) :: (1, 1) :: repeat (1, 2) 37326663 ++ (80498266, 2) :: (1, 1) :: repeat (1, 2) 1236684277 ++ (18415887808, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 169747 with (4951 + 164796)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 329595 with (3 + 2 * 164796)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 11734: M pop12 (164796,) *)
  apply (pop12 164796 [39707; 28719; 6435; 3238; 49; 14; 5] 4951 3 ((349178, 2) :: (1, 1) :: repeat (1, 2) 1651427 ++ (1011835, 2) :: (1, 1) :: repeat (1, 2) 7679103 ++ (4744159, 2) :: (1, 1) :: repeat (1, 2) 37326663 ++ (80498266, 2) :: (1, 1) :: repeat (1, 2) 1236684277 ++ (18415887808, 2) :: (1, 1) :: repeat (1, 2) 38389245592 ++ (27868048285, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78qa: steps 11735-11741 of the CASCADE78 chain. *)
