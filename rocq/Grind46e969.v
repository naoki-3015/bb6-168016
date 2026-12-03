Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 888). *)
Lemma NUM78X1202 : 101249074 = S 101249073.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
