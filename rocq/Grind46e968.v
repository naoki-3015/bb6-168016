Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 887). *)
Lemma NUM78X1201 : 101249074 = 2 * 50624534 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
