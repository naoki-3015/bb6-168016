Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 425). *)
Lemma NUM75X379 : 89086051 = 2 * 44543024 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
