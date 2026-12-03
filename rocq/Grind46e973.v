Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 891). *)
Lemma NUM78X1200 : 101249070 = 2 * 50624534 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
