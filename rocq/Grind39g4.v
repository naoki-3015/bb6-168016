(* ================================================================= *)
(* Phase 71: CASCADE71 segments CASCADE71i. *)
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
               Grind39g3.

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

Lemma CASCADE71i : forall w,
  hsteps (HB [33115; 5971; 3724; 428; 57; 5] 55160 1 67333 (repeat (1, 2) 306490 ++ (485566, 2) :: (1, 1) :: repeat (1, 2) 2675963 ++ (5741123, 2) :: (1, 1) :: repeat (1, 2) 20005395 ++ (2607821, 2) :: (1, 1) :: repeat (1, 2) 83962875 ++ (567886019, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1)
         (HB [33115; 5971; 3724; 428; 57; 5] 361650 1 680313 ((485566, 2) :: (1, 1) :: repeat (1, 2) 2675963 ++ (5741123, 2) :: (1, 1) :: repeat (1, 2) 20005395 ++ (2607821, 2) :: (1, 1) :: repeat (1, 2) 83962875 ++ (567886019, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1).
Proof.
  intro w.
  replace 361650 with (55160 + 306490)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 680313 with (67333 + 2 * 306490)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 323: M pop12 (306490,) *)
  apply (pop12 306490 [33115; 5971; 3724; 428; 57; 5] 55160 67333 ((485566, 2) :: (1, 1) :: repeat (1, 2) 2675963 ++ (5741123, 2) :: (1, 1) :: repeat (1, 2) 20005395 ++ (2607821, 2) :: (1, 1) :: repeat (1, 2) 83962875 ++ (567886019, 2) :: (1, 1) :: repeat (1, 2) 1181183951 ++ (690615540, 2) :: (1, 1) :: repeat (1, 2) 26232447061 ++ (97507663414, 2) :: (1, 1) :: repeat (1, 2) 224257712448 ++ w) 1); closearith.
Qed.

(* CASCADE71j: steps 324-330 of the CASCADE71 chain. *)
