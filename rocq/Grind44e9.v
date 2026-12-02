Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 106). *)
Lemma NUM76X343 : 6400829689 = 6400829691 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
