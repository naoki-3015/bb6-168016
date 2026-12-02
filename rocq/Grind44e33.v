Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 128). *)
Lemma NUM76X382 : 1979593636 = 2 * 726590929 + 526411778.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
