(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78auo. *)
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
               Grind46g791.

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

Lemma CASCADE78auo : forall w,
  hsteps (HB [46071; 25743; 6511; 3605; 739; 531; 83; 54; 5] 74995 1 3 (repeat (1, 2) 315024 ++ (684649, 2) :: (1, 1) :: repeat (1, 2) 3194008 ++ (18286516, 2) :: (1, 1) :: repeat (1, 2) 51762732 ++ (66004314, 2) :: (1, 1) :: repeat (1, 2) 362533757 ++ (642947097, 2) :: (1, 1) :: repeat (1, 2) 2368696912 ++ (4680741133, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [46071; 25743; 6511; 3605; 739; 531; 83; 54; 5] 390019 1 630051 ((684649, 2) :: (1, 1) :: repeat (1, 2) 3194008 ++ (18286516, 2) :: (1, 1) :: repeat (1, 2) 51762732 ++ (66004314, 2) :: (1, 1) :: repeat (1, 2) 362533757 ++ (642947097, 2) :: (1, 1) :: repeat (1, 2) 2368696912 ++ (4680741133, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 390019 with (74995 + 315024)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 630051 with (3 + 2 * 315024)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 33108: M pop12 (315024,) *)
  apply (pop12 315024 [46071; 25743; 6511; 3605; 739; 531; 83; 54; 5] 74995 3 ((684649, 2) :: (1, 1) :: repeat (1, 2) 3194008 ++ (18286516, 2) :: (1, 1) :: repeat (1, 2) 51762732 ++ (66004314, 2) :: (1, 1) :: repeat (1, 2) 362533757 ++ (642947097, 2) :: (1, 1) :: repeat (1, 2) 2368696912 ++ (4680741133, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78aup: steps 33109-33114 of the CASCADE78 chain. *)
