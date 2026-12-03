Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1064). *)
Lemma NUM78X2935 : 48129651 = 48129653 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
