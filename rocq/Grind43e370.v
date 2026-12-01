Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 431). *)
Lemma NUM75X346 : 87470968 = 2 * 43735480 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
