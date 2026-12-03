Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1035). *)
Lemma NUM78X3477 : 55574031 = S 55574030.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
