Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 559). *)
Lemma NUM78X966 : 677569360 = 677569362 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
