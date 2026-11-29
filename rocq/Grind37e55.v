Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 148). *)
Lemma NUM69X70 : 72298474 = 2 * 4400764 + 63496946.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
