Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 160). *)
Lemma NUM76X333 : 726590930 = S 726590929.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
