Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 796). *)
Lemma NUM78X2932 : 170975411 = 170975413 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
