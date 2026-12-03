Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 441). *)
Lemma NUM78X2371 : 1196246512 = S 1196246511.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
