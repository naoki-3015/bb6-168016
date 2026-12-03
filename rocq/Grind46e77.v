Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1067). *)
Lemma NUM78X581 : 47768140 = 47768141 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
