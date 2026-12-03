Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1050). *)
Lemma NUM78X2524 : 51002307 = S 51002306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
