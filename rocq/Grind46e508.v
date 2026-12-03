Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 472). *)
Lemma NUM78X1455 : 977604950 = S 977604949.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
