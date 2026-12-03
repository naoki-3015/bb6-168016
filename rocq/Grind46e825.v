Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 758). *)
Lemma NUM78X1400 : 216110644 = 2 * 108055321 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
