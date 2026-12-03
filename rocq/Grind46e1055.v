Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 965). *)
Lemma NUM78X2197 : 67162347 = 67162349 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
