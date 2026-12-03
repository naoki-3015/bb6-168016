Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1065). *)
Lemma NUM78X2936 : 48129649 = 48129651 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
