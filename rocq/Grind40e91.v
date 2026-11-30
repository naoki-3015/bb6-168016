Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 180). *)
Lemma NUM72X203 : 206783965 = 2 * 22573636 + 161636693.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
