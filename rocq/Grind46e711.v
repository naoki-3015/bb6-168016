Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 655). *)
Lemma NUM78X1168 : 331964358 = S 331964357.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
