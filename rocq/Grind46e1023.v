Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 936). *)
Lemma NUM78X1721 : 80498260 = 80498262 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
