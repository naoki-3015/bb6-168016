Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1036). *)
Lemma NUM78X3482 : 55574027 = 55574029 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
