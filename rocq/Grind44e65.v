Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 157). *)
Lemma NUM76X341 : 726590931 = S 726590930.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
