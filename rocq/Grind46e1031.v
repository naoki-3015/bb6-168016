Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 943). *)
Lemma NUM78X1716 : 79397486 = 2 * 39698741 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
