Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 515). *)
Lemma NUM75X1056 : 49600676 = S 49600675.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
