Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 530). *)
Lemma NUM78X105 : 734876802 = 734876804 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
