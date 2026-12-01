Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 184). *)
Lemma NUM74X591 : 169250161 = 169250163 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
