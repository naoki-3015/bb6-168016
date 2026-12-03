Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1037). *)
Lemma NUM78X3483 : 55574025 = 55574027 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
