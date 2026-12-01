Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 346). *)
Lemma NUM75X734 : 141912437 = 141912439 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
