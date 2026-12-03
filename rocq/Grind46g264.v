(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78oz. *)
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
               Grind46g263.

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

Lemma CASCADE78oz : forall w,
  hsteps (HB [80508; 3777; 2214; 266; 40; 14; 5] 151252 1 274352 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 688536 ++ (475142, 2) :: (1, 1) :: repeat (1, 2) 3839550 ++ (1439038, 2) :: (1, 1) :: repeat (1, 2) 18663330 ++ (25611934, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [80508; 3777; 2214; 266; 40; 14; 5] 151253 1 274354 ((1, 1) :: repeat (1, 2) 688536 ++ (475142, 2) :: (1, 1) :: repeat (1, 2) 3839550 ++ (1439038, 2) :: (1, 1) :: repeat (1, 2) 18663330 ++ (25611934, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 151253 with (151252 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 274354 with (274352 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 11208: M pop12 (1,) *)
  apply (pop12 1 [80508; 3777; 2214; 266; 40; 14; 5] 151252 274352 ((1, 1) :: repeat (1, 2) 688536 ++ (475142, 2) :: (1, 1) :: repeat (1, 2) 3839550 ++ (1439038, 2) :: (1, 1) :: repeat (1, 2) 18663330 ++ (25611934, 2) :: (1, 1) :: repeat (1, 2) 129539661 ++ (445833799, 2) :: (1, 1) :: repeat (1, 2) 977604951 ++ (1412820269, 2) :: (1, 1) :: repeat (1, 2) 18488212660 ++ (104646539471, 2) :: (1, 1) :: repeat (1, 2) 244792725438 ++ (1452737146542, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78pa: steps 11209-11209 of the CASCADE78 chain. *)
