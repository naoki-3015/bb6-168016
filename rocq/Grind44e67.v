Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 159). *)
Lemma NUM76X331 : 726590930 = 2 * 363295463 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
