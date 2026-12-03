Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 949). *)
Lemma NUM78X1804 : 76714661 = 2 * 25396268 + 25922125.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
