Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 317). *)
Lemma NUM76X388 : 51407490 = 51407492 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
