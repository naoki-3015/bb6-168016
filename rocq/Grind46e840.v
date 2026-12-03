Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 771). *)
Lemma NUM78X762 : 202961611 = 202961613 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
