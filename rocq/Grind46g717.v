(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aqf. *)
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
               Grind46g716.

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

Lemma CASCADE78aqf : forall w,
  hsteps (HB [55531; 34511; 4895; 2542; 325; 50; 14; 5] 22349 1 3 (repeat (1, 2) 167020 ++ (41436, 2) :: (1, 1) :: repeat (1, 2) 1141340 ++ (2955012, 2) :: (1, 1) :: repeat (1, 2) 12112955 ++ (7961047, 2) :: (1, 1) :: repeat (1, 2) 60678048 ++ (56802855, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [55531; 34511; 4895; 2542; 325; 50; 14; 5] 189369 1 334043 ((41436, 2) :: (1, 1) :: repeat (1, 2) 1141340 ++ (2955012, 2) :: (1, 1) :: repeat (1, 2) 12112955 ++ (7961047, 2) :: (1, 1) :: repeat (1, 2) 60678048 ++ (56802855, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 189369 with (22349 + 167020)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 334043 with (3 + 2 * 167020)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 30249: M pop12 (167020,) *)
  apply (pop12 167020 [55531; 34511; 4895; 2542; 325; 50; 14; 5] 22349 3 ((41436, 2) :: (1, 1) :: repeat (1, 2) 1141340 ++ (2955012, 2) :: (1, 1) :: repeat (1, 2) 12112955 ++ (7961047, 2) :: (1, 1) :: repeat (1, 2) 60678048 ++ (56802855, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78aqg: steps 30250-30256 of the CASCADE78 chain. *)
