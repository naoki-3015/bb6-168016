(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69de. *)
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
               Grind37e37 Grind37e38 Grind37e39 Grind37e47 Grind37e48 Grind37e49 Grind37e50 Grind37e51 Grind37e88 Grind37e89 Grind37m22 Grind37m28 Grind37m30 Grind37g66.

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

Lemma CASCADE69de : forall w,
  hsteps (HB [16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 42210018 1 82212981 ((74020237, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 1 74020236 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  (* step 3149: sTUP *)
  apply (hsteps_trans _ (HC [16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 42210018 82212980 2 ((74020235, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X412.
    rewrite NUM69X413.
    apply (sTUP [16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 42210018 82212981 74020237 2 ((1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3150: hGRIND_even 41106488 *)
  apply (hsteps_trans _ (HB [16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 42210017 1 82212980 ((2, 2) :: (74020235, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X414.
    rewrite NUM69X415.
    apply (hGRIND_even 41106488 [16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 42210017 ((74020235, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); [exact P69u3150 | exact P69s3150].
  }
  (* step 3151: P TUP2_1 *)
  apply (hsteps_trans _ (HC [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 1 2 ((74020233, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X416.
    rewrite NUM69X417.
    rewrite NUM69X418.
    apply (sTUP2_1 [16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 42210017 82212979 74020235 ((1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3152: P TDN *)
  apply (hsteps_trans _ (HB [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 1 4 ((74020233, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    apply (sTDN [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 ((74020233, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
  }
  (* step 3153: sTUP *)
  apply (hsteps_trans _ (HC [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 3 2 ((74020231, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)).
  {
    rewrite NUM69X419.
    apply (sTUP [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 4 74020233 2 ((1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
  }
  (* step 3154: CLEANG_odd 37010114 *)
  rewrite NUM69X420.
  rewrite NUM69X421.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) by sec_eq.
  apply (CLEANG_odd 37010114 [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212980 ((1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact P69s3154.
Qed.

(* CASCADE69df: steps 3155-3155 of the CASCADE69 chain. *)
