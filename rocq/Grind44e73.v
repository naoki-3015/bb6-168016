Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 164). *)
Lemma NUM76X461 : 657479633 = 657479635 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
