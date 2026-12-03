Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 939). *)
Lemma NUM78X2927 : 80027080 = 2 * 40013538 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
