Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 785). *)
Lemma NUM78X4466 : 183666154 = 183666156 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
