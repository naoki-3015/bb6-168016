Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 468). *)
Lemma NUM78X1417 : 977604951 = S 977604950.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
