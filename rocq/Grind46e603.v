Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 558). *)
Lemma NUM78X961 : 677569362 = 677569364 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
