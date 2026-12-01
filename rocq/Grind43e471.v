Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 522). *)
Lemma NUM75X586 : 41904322 = 41904323 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
