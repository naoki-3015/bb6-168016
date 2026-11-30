Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 61). *)
Lemma NUM71X94 : 129714785 = 2 * 25357323 + 79000139.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
